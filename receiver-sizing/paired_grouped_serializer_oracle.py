"""Exact offline resident-memory / serializer-rate audit for paired record feeds.

Assumptions: N totally ordered logical records, positive integer resident weights
and positive integer serialization work; each record occurs once in each of two
routes, possibly aggregated in distinct contiguous physical-datagram partitions.
Each physical datagram's records become available together, at a finite integer
receipt time. Only one physical datagram is omitted (or none), leaving all
remaining observed timestamps and the noiseless serial service unchanged.
First-copy acceptance; no deadline skipping, eviction, retries or live network.
A record is resident from full arrival until full service completion (includes
the record in service). This is a full finite trace, not a truncated capture.
"""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction


def _prefix(items):
    out=[0]
    for item in items:
        out.append(out[-1]+item)
    return out


def _integers(values,name,positive=False):
    v=tuple(values)
    if any(type(x) is not int or positive and x<=0 for x in v):
        raise ValueError(f"{name}: expected {'positive ' if positive else ''}integer values")
    return v


@dataclass(frozen=True)
class Datagram:
    # Bounds are zero-based, half-open logical record indices.
    lo:int
    hi:int
    time:int
    label:str=""


@dataclass(frozen=True)
class GroupID:
    route:int
    ordinal:int


class _MinSlopeHull:
    """Increasing-y insertion, gives maximal slope to a point on the right."""
    def __init__(self):
        self.h=[]
    def add(self,x,y,k,g):
        if self.h and x<=self.h[-1][0]:
            return
        while len(self.h)>1:
            a,b=self.h[-2:]
            if (b[1]-a[1])*(x-b[0])<(y-b[1])*(b[0]-a[0]):
                break
            self.h.pop()
        self.h.append((x,y,k,g))
    def max_slope(self,x,y):
        """Return p maximizing (y-p.y)/(x-p.x); p.x>=x signals no finite rate."""
        if not self.h or x is None:
            return None
        h=self.h
        if x<=h[-1][0]:
            return h[-1]
        a,b=0,len(h)-1
        while a<b:
            j=(a+b)//2
            p,q=h[j],h[j+1]
            if (y-p[1])*(x-q[0])<=(y-q[1])*(x-p[0]):
                a=j+1
            else:
                b=j
        return h[a]


class PairedTrace:
    def __init__(self,resident_weights,route_a,route_b,service_work=None):
        self.w=_integers(resident_weights,"resident weights",True)
        n=len(self.w)
        if not n: raise ValueError("empty trace")
        self.n=n
        self.v=self.w if service_work is None else _integers(service_work,"service work",True)
        if len(self.v)!=n:raise ValueError("wrong serialization-work length")
        self.W=_prefix(self.w)
        self.V=_prefix(self.v)
        self.routes=tuple(tuple(Datagram(*g) if not isinstance(g,Datagram) else g
                                  for g in group) for group in (route_a,route_b))
        self.owner=[]; self.times=[]
        for r,groups in enumerate(self.routes):
            data=[]; who=[]; expected=0
            for k,p in enumerate(groups):
                if (type(p.lo) is not int or type(p.hi) is not int or type(p.time) is not int
                    or p.lo!=expected or not p.lo<p.hi<=n):
                    raise ValueError(f"route {r}: groups must partition records 0..N with integer timestamps")
                who.extend([GroupID(r,k)]*(p.hi-p.lo))
                data.extend([p.time]*(p.hi-p.lo))
                expected=p.hi
            if expected!=n:
                raise ValueError(f"route {r}: incomplete alternate trace")
            self.owner.append(tuple(who))
            self.times.append(tuple(data))
        self.f=tuple(min(a,b) for a,b in zip(*self.times))
        fv={}
        for t,w in zip(self.f,self.w):
            fv[t]=fv.get(t,0)+w
        self.f_keys=sorted(fv)
        self.f_sum=_prefix([fv[t] for t in self.f_keys])
        self.event_keys=sorted(set(self.times[0]+self.times[1]))
        self.alt={}
        for r,groups in enumerate(self.routes):
            for k,p in enumerate(groups):
                vals=sorted((self.times[1-r][i],self.w[i]) for i in range(p.lo,p.hi))
                self.alt[GroupID(r,k)]=tuple(t for t,w in vals),_prefix([w for t,w in vals])

    def _group(self,g):
        if g is None:return None
        if not isinstance(g,GroupID) or g.route not in (0,1) or not 0<=g.ordinal<len(self.routes[g.route]):
            raise ValueError("invalid physical datagram")
        return self.routes[g.route][g.ordinal]

    def arrivals(self,g=None):
        p=self._group(g)
        if p is None:return self.f
        return self.f[:p.lo]+self.times[1-g.route][p.lo:p.hi]+self.f[p.hi:]

    def _before(self,scaled_t,num,g,f_scaled):
        """Bytes arrived strictly before t=scaled_t/num."""
        arrived=self.f_sum[bisect_left(f_scaled,scaled_t)]
        if g is not None:
            p=self._group(g)
            if p.time*num<scaled_t:
                keys,sums=self.alt[g]
                # first integer arrival time >= scaled_t/num
                cut=(scaled_t+num-1)//num
                arrived-=sums[-1]-sums[bisect_left(keys,cut)]
        return arrived

    def peak(self,rate):
        """O(N log N) exact robust peak, bytes, with one physical omission witness."""
        R=Fraction(str(rate)) if not isinstance(rate,Fraction) else rate
        if R<=0:raise ValueError("serializer rate must be positive")
        num,den=R.numerator,R.denominator
        scaled_f=[x*num for x in self.f_keys]
        S=[x*den for x in self.V]
        base=None;finished=None; partial=[None,None];previous=[None,None]
        result=None
        for j in range(self.n):
            k=(self.f[j]*num-S[j],j,None)
            if base is None or k[0]>base[0]:base=k
            candidates=[(base,None)]
            for r in (0,1):
                g=self.owner[r][j]
                if g!=previous[r]:
                    partial[r]=None;previous[r]=g
                k=(self.times[1-r][j]*num-S[j],j,g)
                if partial[r] is None or k[0]>partial[r][0]: partial[r]=k
                if self._group(g).hi==j+1:
                    if finished is None or partial[r][0]>finished[0]:finished=partial[r]
                else:
                    candidates.append((partial[r],g))
            if finished is not None:
                candidates.append((finished,finished[2]))
            for key,g in candidates:
                controlling=max((base,key),key=lambda u:u[0])
                t=S[j+1]+controlling[0]
                bytes_now=self._before(t,num,g,scaled_f)-self.W[j]
                if result is None or bytes_now>result["resident"]:
                    result=dict(resident=bytes_now,omitted=g,just_before=Fraction(t,num),
                                first_uncompleted=j,serialization_driver=controlling[1])
        return result

    def replay(self,rate,g=None):
        """Independent single scenario event replay, auditing exact byte occupancy."""
        R=Fraction(str(rate)) if not isinstance(rate,Fraction) else rate
        if R<=0:raise ValueError("serializer rate must be positive")
        a=self.arrivals(g)
        done=[];t=None
        for x,v in zip(a,self.v):
            t=(x if t is None else max(t,x))+Fraction(v)/R
            done.append(t)
        events={}
        for x,y,w in zip(a,done,self.w):
            q=events.setdefault(x,[0,0]);q[0]+=w
            q=events.setdefault(y,[0,0]);q[1]+=w
        resident=0;best=0; where=None;kind=None
        for t,(arrive,leave) in sorted(events.items()):
            if resident>best:best=resident;where=t;kind="just_before"
            resident+=arrive-leave
            if resident>best:best=resident;where=t;kind="at_after"
        assert resident==0
        return dict(resident=best,time=where,kind=kind,completed=tuple(done),arrivals=a)

    def max_postarrival_latency(self,rate):
        """O(N) worst receiver-ingress-to-completion time, not sender-to-receiver latency.

        An omitted datagram may change *both* a record's admission and its
        completion, hence this is not worst completion minus baseline ingress.
        Returns a physical datagram (or baseline) and a replayable record.
        """
        R=Fraction(str(rate)) if not isinstance(rate,Fraction) else rate
        if R<=0:raise ValueError("serializer rate must be positive")
        num,den=R.numerator,R.denominator
        S=[x*den for x in self.V]
        base=None;finished=None;partial=[None,None];previous=[None,None]
        winner=None
        for j in range(self.n):
            options=[(self.v[j]*den,None,j)]  # Arrival of j is itself the bottleneck.
            for key in (base,finished):
                if key is not None:
                    options.append((S[j+1]+key[0]-self.f[j]*num,key[2],key[1]))
            for r in (0,1):
                g=self.owner[r][j]
                if g!=previous[r]:partial[r]=None;previous[r]=g
                t=self.times[1-r][j]*num
                if base is not None:
                    earlier=base if partial[r] is None else max((base,partial[r]),key=lambda q:q[0])
                    options.append((S[j+1]+earlier[0]-t,g,earlier[1]))
                k=(t-S[j],j,g)
                if partial[r] is None or k[0]>partial[r][0]:partial[r]=k
                if self._group(g).hi==j+1:
                    if finished is None or partial[r][0]>finished[0]:finished=partial[r]
            q,g,k=max(options,key=lambda z:z[0])
            if winner is None or q>winner[0]:winner=(q,g,k,j)
            k=(self.f[j]*num-S[j],j,None)
            if base is None or k[0]>base[0]:base=k
        q,g,k,j=winner
        return dict(latency=Fraction(q,num),omitted=g,record=j,serialization_driver=k)

    def _inclusive(self,t,g):
        resident=self.f_sum[bisect_right(self.f_keys,t)]
        if g is not None:
            p=self._group(g)
            if p.time<=t:
                keys,sums=self.alt[g]
                resident-=sums[-1]-sums[bisect_right(keys,t)]
        return resident

    def _threshold(self,cap,g):
        """First grouped timestamp where arrived bytes strictly exceed cap."""
        if cap>=self.W[-1]:return None
        if g is None:
            return self.f_keys[bisect_right(self.f_sum,cap)-1]
        lo,hi=0,len(self.event_keys)-1
        while lo<hi:
            m=(lo+hi)//2
            if self._inclusive(self.event_keys[m],g)>cap:hi=m
            else:lo=m+1
        return self.event_keys[lo]

    def min_rate(self,buffer_bytes,deadlines=None):
        """Exact minimum positive R or zero infimum, O(N log²N) time, O(N) memory.

        The threshold is conditional on the stated first-copy/full-completion
        resident convention. Each optional deadline is an integer absolute time,
        inclusive for service completion. There is no artificial timeout.
        """
        if type(buffer_bytes) is not int or buffer_bytes<0:
            raise ValueError("buffer_bytes must be a nonnegative integer")
        if deadlines is not None:
            deadlines=_integers(deadlines,"deadlines")
            if len(deadlines)!=self.n:raise ValueError("wrong deadline length")
        base=_MinSlopeHull()
        finished=[_MinSlopeHull(),_MinSlopeHull()]
        active=[None,None];previous=[None,None]
        rate=Fraction(0); reason=None
        for j in range(self.n):
            base.add(self.f[j],self.V[j],j,None)
            cap=buffer_bytes+self.W[j]
            def cutoff(g):
                t=self._threshold(cap,g)
                if deadlines is None:return t
                return deadlines[j] if t is None else min(t,deadlines[j])
            t0=cutoff(None)
            evaluate=[(base,t0)]
            for r in (0,1):
                g=self.owner[r][j];p=self._group(g)
                if g!=previous[r]:
                    previous[r]=g;active[r]=_MinSlopeHull()
                active[r].add(self.times[1-r][j],self.V[j],j,g)
                if p.hi==j+1:
                    for k in range(p.lo,p.hi):
                        finished[r].add(self.times[1-r][k],self.V[k],k,g)
                else:
                    evaluate.append((active[r],cutoff(g)))
                evaluate.append((finished[r],t0))
            for hull,T in evaluate:
                point=hull.max_slope(T,self.V[j+1])
                if point is None:
                    continue
                when,work,k,g=point
                if T<=when:
                    return dict(status="no_finite_rate",rate=None,
                                witness=dict(omitted=g,first_uncompleted=j,
                                             serialization_driver=k,latest_completion=T,
                                             driver_arrival=when,
                                             prefix_work=self.V[j+1]-work))
                q=Fraction(self.V[j+1]-work,T-when)
                if q>rate:
                    rate=q
                    reason=dict(omitted=g,first_uncompleted=j,serialization_driver=k,
                                latest_completion=T,driver_arrival=when,
                                prefix_work=self.V[j+1]-work)
        return dict(status="finite" if rate else "zero_infimum",rate=rate,witness=reason)
