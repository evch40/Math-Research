"""Independent finite-trace grouped-packet RAM checker. Offline timestamps only.
Requires numpy. Rates are positive integers in decimal Mbit/s; weights and work
are bytes; receive timestamps are integer ns. Arrival and completion at the
same timestamp are treated atomically. No raw sample data is distributed.
"""
import numpy as np

def fifo(h, q, t):
    ticks = q*t
    return h[1:]+np.maximum.accumulate(ticks-h[:-1])

def run(x, rate, w=None, work=None, trace_replay=True):
    x=np.asarray(x, dtype=np.int64)
    n=len(x); assert n and x.shape==(n,8) and (x[:,0]==np.arange(n)).all()
    # Cols: dense record ID, receive A/B ns, logical size, starts A/B, counts A/B
    a,b,wa,ga,gb,na,nb = (x[:,k] for k in range(1,8))
    w=wa if w is None else np.asarray(w,dtype=np.int64)
    work=wa if work is None else np.asarray(work,dtype=np.int64)
    assert type(rate) is int and 0<rate<=1000000 and (w>0).all() and (work>0).all()
    t0=min(a.min(),b.min()); a=a-t0; b=b-t0
    # 8000 ticks per byte gives (8000/rate) ns/byte with 1/rate ns per tick.
    # Keep displayed unit products inside the 64-bit arithmetic budget.
    assert int(max(a.max(),b.max()))*rate+8000*sum(map(int,work))<2**60
    id=np.arange(n); W=np.r_[0,np.cumsum(w)]; H=np.r_[0,8000*np.cumsum(work)]
    f=np.minimum(a,b); A=a*rate; B=b*rate; f0=f*rate
    o=np.argsort(f,kind='stable'); s=f0[o]; ws=np.r_[0,np.cumsum(w[o])]
    def F(t): return ws[np.searchsorted(s,t,side='left')]
    def peak(t, c): 
        st=t.argsort(kind='stable'); qt=np.r_[0,w[st].cumsum()][np.searchsorted(t[st],c,side='left')]-W[:-1];return int(qt.max())
    c0=fifo(H,rate,f); base=F(c0)-W[:-1]; j=int(base.argmax())
    best=(int(base[j]),-1,-1,j); clocks=[]; rowonly=np.maximum(a,b)
    for r,(own,alt,g,ng) in enumerate([(A,B,ga,na),(B,A,gb,nb)]):
        # Validate actual contiguous packets; do not silently assign boundary aliases.
        assert (ng>0).all() and ((g<=id)&(id<g+ng)).all() and (g>=0).all() and (g+ng<=n).all()
        assert (g[g]==g).all() and (g[g+ng-1]==g).all() and (ng[g]==ng).all()
        assert (own[g]==own).all()
        t=alt-H[:-1];pm=np.maximum.accumulate(t); past=np.where(g>0,pm[np.maximum(g-1,0)],-2**61)
        cp=np.maximum(c0,H[1:]+past);qp=F(cp)-W[:-1];jp=int(qp.argmax())
        if int(qp[jp])>best[0]:
            assert g[jp]>0; k=int(np.argmax(t[:g[jp]]));best=(int(qp[jp]),r,int(g[k]),jp)
        # For bounded groups local prefix maxima in O(n*maximum_group_length).
        # Generic logarithmic method is separate; this implementation is intentionally independent.
        loc=t.copy()
        for z in range(1,int(ng.max())):
            zidx=id-g>=z; loc[zidx]=np.maximum(loc[zidx],t[id[zidx]-z])
        cg=np.maximum(c0,H[1:]+loc)
        if np.all(np.diff(alt)>=0):
            # alt index lookup only valid if this entire route is ordered.
            L=np.maximum(g,np.searchsorted(alt,cg,side='left')); U=g+ng
            miss=np.where((L<U)&(own<cg),W[U]-W[np.minimum(L,n)],0)
        else:
            miss=np.zeros(n,dtype=np.int64)
            for z in range(int(ng.max())):
                ok=(z<ng)&(own<cg);ii=id[ok];ii=ii[alt[g[ii]+z]>=cg[ii]]
                miss[ii]+=w[g[ii]+z]
        qg=F(cg)-W[:-1]-miss;jg=int(qg.argmax())
        if int(qg[jg])>best[0]:best=(int(qg[jg]),r,int(g[jg]),jg)
        clocks.append(np.maximum(cp,cg))
    cb=np.maximum(*clocks); extra=(cb-c0).max()
    if trace_replay:
        tm=f0.copy()
        if best[1]>=0:
            start=best[2];g,ng,alt=(ga,na,B) if best[1]==0 else (gb,nb,A)
            tm[start:start+ng[start]]=alt[start:start+ng[start]]
        cp=H[1:]+np.maximum.accumulate(tm-H[:-1])
        assert peak(tm,cp)==best[0],(peak(tm,cp),best)
    gap=(np.abs(A-B)).max(); naive=(F(c0+gap)-W[:-1]).max()
    return dict(exact_bytes=best[0],pristine_bytes=int(base.max()),
        worst_whole_route_bytes=max(peak(A,fifo(H,rate,a)),peak(B,fifo(H,rate,b)),int(base.max())),
        independent_record_upper=int((F(fifo(H,rate,rowonly))-W[:-1]).max()),
        global_lag_upper=int(naive),max_extra_ns=float(extra/rate),witness=best[1:])
