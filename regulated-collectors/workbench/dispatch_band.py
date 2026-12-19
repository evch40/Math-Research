"""Bound a common-dispatch policy using the published independent-box solver.

For t in [0,1], normalized active injections a_j may differ independently
from t by up to delta, clipped to [0,1]. Mapping to each input bus's MW
range is affine. This is a stipulated operating policy, not a wind model.
Outputs use ordinary float arithmetic, not outward-rounded intervals.
"""
from dataclasses import replace
import math
import numpy as np
from pathlib import Path
import sys
# The paper's reference engine lives one directory above the workbench.
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radial_inverter_envelope import exact, source_case

def bounded_dispatch(case, delta, pieces):
    if not math.isfinite(delta) or not 0 <= delta <= 1:
        raise ValueError("delta must be a finite fraction in [0,1]")
    if type(pieces) is not int or pieces < 1:
        raise ValueError("pieces must be a positive integer")
    if case.pq:
        raise ValueError("Only voltage-regulated non-slack buses are supported")
    n=len(case.parent)
    lo=np.asarray(case.p_lo); span=np.asarray(case.p_hi)-lo
    def innerbox(a,b):
        L=tuple(lo+max(0.,a-delta)*span)
        U=tuple(lo+min(1.,b+delta)*span)
        rows,_=exact(replace(case,p_lo=L,p_hi=U))
        return np.array([r['s_max'] for r in rows[1:]])
    # All inner boxes are feasible at the particular common center t. An
    # outer box covers the full segment of t, including every allowed deviation.
    below=np.zeros(n-1); above=np.zeros(n-1)
    for j in range(pieces):
        a=j/pieces; b=(j+1)/pieces
        for t in (a,(a+b)/2):
            below=np.maximum(below,innerbox(t,t))
        above=np.maximum(above,innerbox(a,b))
    below=np.maximum(below,innerbox(1.,1.))
    if np.any(below>above+1e-8):
        raise ArithmeticError('Inverted bracket: too close to numerical precision')
    return below,above

def common_targets(case):
    """Choose static targets for synchronous normalized dispatch, ignoring losses first.
    Fixed slack, no active shunts, no taps, voltage-regulated buses only.
    This design formula is not itself a guarantee; always replay the AC model.
    """
    if case.pq or case.fixed_q or case.p_add: raise ValueError("simple regulated case required")
    n=len(case.parent);lo=np.array(case.p_lo);hi=np.array(case.p_hi)
    sublo=lo.copy();subhi=hi.copy();a=np.zeros(n); A=np.zeros((n,n))
    for i in range(n-1,0,-1):
        j=case.parent[i];e=case.edges[i]
        sublo[j]+=sublo[i];subhi[j]+=subhi[i]
        a[i]=e.r/e.x; h=.5/e.x
        A[i,i]+=h-e.b/2;A[j,j]+=h-e.b/2;A[i,j]-=h;A[j,i]-=h
    bias=np.zeros(n)
    for i in range(1,n):
        child=np.flatnonzero(np.array(case.parent)==i)
        q0=-a[i]*lo[i]+sum((a[c]-a[i])*sublo[c] for c in child)
        q1=-a[i]*hi[i]+sum((a[c]-a[i])*subhi[c] for c in child)
        choices=[-q0,-q1]
        if abs(q1-q0)>1e-14:
            choices.append((lo[i]**2-hi[i]**2+q0**2-q1**2)/(2*(q1-q0)))
        def sz(b): return max(math.hypot(lo[i],b+q0),math.hypot(hi[i],b+q1))
        bias[i]=min(choices,key=sz)
    W0=case.voltage[0]**2
    W=np.r_[W0,np.linalg.solve(A[1:,1:],bias[1:]-A[1:,0]*W0)]
    if min(W)<=0: raise ValueError("Nonpositive voltage in candidate schedule")
    return tuple(round(math.sqrt(w),8) for w in W)

def demo():
    c,_=source_case(False,1.)
    out=[]
    for floor in (0.,.5):
        cc=replace(c,p_lo=(0.,)+(floor,)*(len(c.parent)-1))
        for label,v in [('full-box design',(1.,1.00378261,1.00531292,1.00563864,1.00572894,1.00577051,1.00612611,1.00624687)),('synchronous design',common_targets(cc))]:
            cc=replace(cc,voltage=v)
            _,meta=exact(cc)
            for delta in (0.,.05,.25,.5):
                low,high=bounded_dispatch(cc,delta,64)
                out.append(dict(plan=label, minimum_generation_mw=10*floor, static_voltage_targets_pu=v,
                    max_fractional_deviation=delta,dispatch_subintervals=64,
                    bus_1_terminal_mva_lower=float(low[0]*10), bus_1_terminal_mva_upper=float(high[0]*10),
                    highest_other_terminal_mva_upper=float(max(high[1:])*10),
                    all_line_currents_within_limits_over_independent_box=bool(meta['within_current_limits'])))
    return out
if __name__=='__main__':
    import json
    print(json.dumps(demo(),indent=2,allow_nan=False))
