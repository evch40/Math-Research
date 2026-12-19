"""Attaining witnesses for published regulated collector projection solver.

Input and output use the same balanced per-unit conventions as
radial_inverter_envelope.py. Synthetic analysis only. A worst-case witness
establishes attainability under model assumptions, not equipment suitability.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from dataclasses import replace
import cmath
import math

from radial_inverter_envelope import (
    network, prefix_pieces, min_pieces, max_mva, max_filter, pq_line, clip,
)


def _inside(x, lo, hi, tol, label):
    if not (math.isfinite(x) and lo - tol <= x <= hi + tol):
        raise ValueError(f"{label}={x!r} outside [{lo!r}, {hi!r}]")
    return min(hi, max(lo, x))


def _decompose(target, intervals, tol):
    """One point of an interval product with the exact declared sum (up to tol)."""
    vals = [a for a, _ in intervals]
    lo = math.fsum(vals)
    hi = math.fsum(b for _, b in intervals)
    todo = _inside(target, lo, hi, tol, "required power balance") - lo
    for j, (a, b) in enumerate(intervals):
        take = min(max(0.0, todo), b - a)
        vals[j] += take
        todo -= take
    if abs(math.fsum(vals) - target) > tol:
        raise ValueError("reconstructed interval sum has an excessive residual")
    return vals


class WitnessEngine:
    """One fixed-magnitude tree; keep scalar-extremum and physical replay checks distinct."""

    def __init__(self, case, net=None, atol=2e-8):
        if not (math.isfinite(atol) and atol > 0):
            raise ValueError("atol must be finite and positive")
        self.case, self.atol = case, atol
        self.q0, self.H, self.children, self.meta = network(case) if net is None else net
        self.n = len(case.parent)
        self.off = case.p_add or (0.0,) * self.n
        self.fixed_q = case.fixed_q or (0.0,) * self.n
        self.initial = [0.0] + [
            l/2 + u/2 for l, u in zip(case.p_lo[1:], case.p_hi[1:])
        ]
        self.child_circle = [None] * self.n
        for terms in self.children:
            for circle, _, _, i in terms:
                self.child_circle[i] = circle
        self._cache = {}

    def _pieces(self, bus):
        if bus not in self._cache:
            H = self.H[bus]
            terms = self.children[bus]
            lo, hi = self.case.p_lo[bus], self.case.p_hi[bus]
            upper = prefix_pieces(H, terms, self.q0[bus], lo, hi)
            lower = min_pieces(H, terms, self.q0[bus], lo, hi)
            # Exactly the pinned solver's order and tie break.
            order = [i for _, i in sorted(
                (-C.secant(L, U), i) for C,L,U,i in terms if U>L
            )]
            self._cache[bus] = upper, lower, order
        return self._cache[bus]

    def _regulated_theta(self, child, u):
        case = self.case
        e = case.edges[child]
        g, b = e.y.real, -e.y.imag
        H = self.H[child]
        u = _inside(u, *self.meta["sent_intervals"][child], self.atol, "sent active power")
        theta = math.asin(H.norm(u)) + math.atan2(g, b)
        return _inside(theta, *self.meta["theta_rad"][child], self.atol, "relative phase")

    def _push(self, p_inputs, requests):
        """Traverse only constrained nodes; no recursion-depth limit."""
        case, tol = self.case, self.atol
        stack = list(requests)
        while stack:
            child, target, form = stack.pop()
            e = case.edges[child]
            parent = case.parent[child]
            if form == "received":
                target = _inside(target, *self.meta["received_intervals"][child], tol,
                                 "received active power")
            if child in case.pq:
                if form != "received":
                    raise ValueError("passive leaf uses received active transfer")
                # Invert the actual high-voltage chart. Bisection via the public
                # pq_line avoids subtracting nearly equal circle terms near beta=0.
                m, c = case.pq[child]
                v = case.voltage[parent]**2
                p0, p1 = case.p_lo[child], case.p_hi[child]
                P_target = -target
                for _ in range(64):
                    mid = p0/2+p1/2
                    if mid == p0 or mid == p1:
                        break
                    sp = pq_line(e, v, mid, m, c)[0]
                    if sp < P_target:
                        p0 = mid
                    else:
                        p1 = mid
                p_inputs[child] = min((p0, p1), key=lambda p:
                    abs(pq_line(e, v, p, m, c)[0]-P_target))
                if abs(pq_line(e, v, p_inputs[child], m, c)[0]-P_target)>tol:
                    raise ValueError("passive-leaf transfer inversion failed")
                continue
            H = self.H[child]
            if form == "received":
                # t = C.a+C.R sin(theta+shift), u = H.a+H.R sin(theta−shift)
                C = self.child_circle[child]
                shift = math.atan2(e.y.real, -e.y.imag)
                theta = math.asin(C.norm(target))-shift
                theta = _inside(theta, *self.meta["theta_rad"][child], tol,
                                "relative phase from received active power")
                u = H.a+H.R*math.sin(theta-shift)
            elif form == "angle":
                theta = _inside(target, *self.meta["theta_rad"][child], tol, "specified angle")
                shift = math.atan2(e.y.real, -e.y.imag)
                u = H.a+H.R*math.sin(theta-shift)
            elif form == "sent":
                u = target
            else:
                raise ValueError("unknown transfer form")
            kids = self.children[child]
            p_inputs[child], *targets = _decompose(
                u, [(case.p_lo[child], case.p_hi[child])] +
                   [(l, h) for _, l, h, _ in kids], tol)
            stack.extend((j, t, "received") for (_, _, _, j), t in zip(kids, targets))

    def replay(self, p_inputs):
        """Forward tree feasibility plus direct complex nodal and branch calculation.

        Non-slack PV inputs are net injections. Passive leaf inputs are consumption.
        Root input is a placeholder, not a prescribed slack injection.
        """
        if len(p_inputs) != self.n:
            raise ValueError("wrong scenario vector length")
        case, tol = self.case, self.atol
        p = [0.] + [
            _inside(float(p_inputs[i]), case.p_lo[i], case.p_hi[i], tol, f"active input {i}")
            for i in range(1,self.n)
        ]
        t = [0.] * self.n
        delta=[0.] * self.n
        vmag=list(case.voltage)
        for i in range(self.n-1,0,-1):
            j=case.parent[i]; e=case.edges[i]; g=e.y.real; b=-e.y.imag
            if i in case.pq:
                m,c=case.pq[i]
                P,Q,_,vleaf=pq_line(e,vmag[j]**2,p[i],m,c)
                vchild=vmag[j]-complex(e.r,e.x)*complex(P,-Q)/vmag[j]
                vmag[i]=math.sqrt(vleaf)
                if abs(vmag[i]-abs(vchild))>tol:
                    raise ValueError("passive-leaf voltage replay disagreement")
                delta[i]=cmath.phase(vchild); t[i]=-P
            else:
                u=p[i]+math.fsum(t[c] for _,_,_,c in self.children[i])
                delta[i]=self._regulated_theta(i,u)
                C=vmag[i]*vmag[j]
                t[i]=-g*vmag[j]**2+C*(g*math.cos(delta[i])+b*math.sin(delta[i]))
        angle=[0.] * self.n
        for i in range(1,self.n):
            angle[i]=angle[case.parent[i]]+delta[i]
        powers=[0j]*self.n
        current=[None]*self.n
        terminal_s=[None]*self.n
        for i in range(1,self.n):
            j=case.parent[i]; e=case.edges[i]
            # Relative-angle products are more accurate than subtracting absolute
            # phasors when branch angles are small in a deep tree.
            A=cmath.rect(vmag[i],delta[i]); B=complex(vmag[j],0.0)
            line=e.y*(A-B)
            a=line+1j*e.b*A/2
            b=-line+1j*e.b*B/2
            Si=A*a.conjugate(); Sj=B*b.conjugate()
            powers[i]+=Si; powers[j]+=Sj
            current[i]=(abs(a),abs(b)); terminal_s[i]=(abs(Si),abs(Sj))
        p_net=[S.real for S in powers]
        q_net=[S.imag for S in powers]
        residuals=[]
        for i in range(1,self.n):
            expected=-p[i] if i in case.pq else p[i]
            residuals.append(abs(p_net[i]-expected))
            if i in case.pq:
                m,c=case.pq[i]; residuals.append(abs(q_net[i]+m*p[i]+c))
        residual=max(residuals,default=0.0)
        if residual>tol:
            raise ValueError(f"physical phasor balance residual {residual:.4g} exceeds tolerance")
        p_conv=[p_net[i]+self.off[i] for i in range(self.n)]
        q_conv=[q_net[i]+self.fixed_q[i] for i in range(self.n)]
        return dict(
            p_inputs_pu=p, p_net_pu=p_net, q_net_pu=q_net,
            p_converter_pu=p_conv, q_converter_pu=q_conv,
            converter_apparent_pu=list(map(math.hypot,p_conv,q_conv)),
            voltage_pu=vmag, phase_rad=angle, line_angle_rad=delta,
            terminal_current_pu=current, terminal_apparent_pu=terminal_s,
            max_balance_error_pu=residual,
        )

    def _verified(self, p, value, objective, family, evaluate, **details):
        report=self.replay(p)
        got=evaluate(report)
        if 'q_expected_at_selected_pu' in details:
            bus=details['selected_bus']
            details['q_replay_at_selected_pu']=report['q_converter_pu'][bus]
            if abs(details['q_replay_at_selected_pu']-details['q_expected_at_selected_pu'])>self.atol:
                raise ValueError('reactive operating point disagrees with its envelope piece')
        err=abs(got-value)
        if not (math.isfinite(got) and err<=self.atol):
            raise ValueError(f"{objective} witness disagrees with bound: {got!r} vs {value!r}")
        return dict(p_inputs_pu=report["p_inputs_pu"], value=value, replay_value=got,
                    abs_error=err, objective=objective, reconstruction_family=family,
                    slack_p_net_pu=report["p_net_pu"][0], max_balance_error_pu=report["max_balance_error_pu"],
                    verified=True, **details)

    def local(self, bus, kind, filt=(.005,.12), disk_center=(0.0,0.0)):
        """Return a replay-verified extremal converter or root-Q operating witness."""
        if not 0<=bus<self.n or bus in self.case.pq:
            raise ValueError("local converter objectives require a regulated bus")
        if kind not in {"q_min","q_max","s_max","filter_v"}:
            raise ValueError("unsupported local objective")
        cP,cQ=map(float,disk_center)
        rf,xf=map(float,filt)
        if not all(map(math.isfinite,(cP,cQ,rf,xf))):
            raise ValueError("objective parameter must be finite")
        case=self.case
        inputs=self.initial.copy()
        if bus==0:
            if kind not in {"q_min","q_max"}:
                raise ValueError("published slack solver exposes Q extrema only")
            values=[]
            for C,l,u,i in self.children[0]:
                t=clip(C.a,l,u) if kind=="q_min" else max((l,u),key=C.q)
                values.append((C.q(t),i,t))
            self._push(inputs,[(i,t,"received") for _,i,t in values])
            q=self.q0[0]+math.fsum(v for v,_,_ in values)
            return self._verified(inputs,q,kind,"slack_separable",
                                  lambda x:x["q_converter_pu"][0],selected_bus=0)

        upper,lower,order=self._pieces(bus)
        candidates=[]
        def add(family,j,z,value):
            candidates.append((value,family,j,z))
        for family,pieces in (("prefix",upper),("minimum",lower)):
            if kind=="q_min" and family!="minimum":
                continue
            if kind=="q_max" and family!="prefix":
                continue
            for j,pc in enumerate(pieces):
                if kind=="q_min":
                    z=clip(0.,pc.zl,pc.zu); add(family,j,z,pc.q(z))
                elif kind=="q_max":
                    for z in (pc.zl,pc.zu): add(family,j,z,pc.q(z))
                elif kind=="s_max":
                    val,p,_=max_mva(replace(pc,B=pc.B-cQ),self.off[bus]-cP)
                    z=_inside((p-pc.A)/pc.D,pc.zl,pc.zu,self.atol,"MVA piece parameter")
                    add(family,j,z,val)
                else:
                    val,p,_=max_filter(pc,self.off[bus],case.voltage[bus],rf,xf)
                    z=_inside((p-pc.A)/pc.D,pc.zl,pc.zu,self.atol,"filter piece parameter")
                    add(family,j,z,val)
        value,family,j,z=(min if kind=="q_min" else max)(candidates,key=lambda x:x[0])
        pc=(upper if family=="prefix" else lower)[j]
        p_i=_inside(pc.p(z),case.p_lo[bus],case.p_hi[bus],self.atol,"local active input")
        inputs[bus]=p_i
        picked=set(order[:j]) if family=="prefix" else set()
        req=[]
        for C,l,u,k in self.children[bus]:
            t=(u if k in picked else l) if family=="prefix" else clip(C.a-C.R*z,l,u)
            req.append((k,t,"received"))
        self._push(inputs,req)
        def calc(out):
            p=out["p_converter_pu"][bus];q=out["q_converter_pu"][bus]
            if kind in {"q_min","q_max"}:
                return q
            if kind=="s_max":
                return math.hypot(p-cP,q-cQ)
            v=case.voltage[bus]
            return abs(v+complex(rf,xf)*complex(p,-q)/v)
        return self._verified(inputs,value,kind,family,calc,selected_bus=bus,
                              p_net_at_selected_pu=p_i,
                              q_expected_at_selected_pu=pc.q(z))

    def terminal(self, child, end="child", quantity="apparent"):
        """Attain a particular terminal's worst current or apparent power."""
        if not 1<=child<self.n or end not in {"child","parent"} or quantity not in {"apparent","current"}:
            raise ValueError("invalid line or terminal quantity")
        case=self.case; parent=case.parent[child]; e=case.edges[child]
        p=self.initial.copy()
        k=0 if end=="child" else 1
        if child in case.pq:
            # The parent voltage is fixed, ell(p) is nondecreasing, and
            # leaf-side apparent consumption hypot(p,m p+c) is nondecreasing.
            p[child]=case.p_hi[child]
            m,c=case.pq[child]
            P,Q,ell,_=pq_line(e,case.voltage[parent]**2,p[child],m,c)
            value=math.sqrt(ell) if quantity=="current" else (
                math.hypot(p[child],m*p[child]+c) if k==0 else math.hypot(P,Q))
            chosen_theta=None
            family="passive_leaf_order"
        else:
            y=e.y; sh=1j*e.b/2
            Vi,Vj=case.voltage[child],case.voltage[parent]
            a,b=((y+sh)*Vi,-y*Vj) if k==0 else (-y*Vi,(y+sh)*Vj)
            lo,hi=self.meta["theta_rad"][child]
            angles=[lo,hi]
            coef=a*b.conjugate()
            if abs(coef)>0:
                z0=-cmath.phase(coef)
                z=z0+2*math.pi*math.ceil((lo-z0)/(2*math.pi))
                if lo<=z<=hi:
                    angles.append(z)
            def current(theta):
                return abs(a*cmath.rect(1.0,theta)+b)
            chosen_theta=max(angles,key=current)
            value=current(chosen_theta)*(1. if quantity=="current" else (Vi,Vj)[k])
            self._push(p,[(child,chosen_theta,"angle")])
            family="terminal_angle_stationary_or_endpoint"
        key="terminal_current_pu" if quantity=="current" else "terminal_apparent_pu"
        return self._verified(p,value,"terminal_"+quantity,family,
                              lambda out:out[key][child][k],selected_edge_child=child,
                              terminal=end,angle_rad=chosen_theta)
