"""Dyadic branch and bound on *all* DC densities (floating evaluation, analytic tail majorants)."""
import numpy as np, math,csv,heapq
from scipy.optimize import minimize_scalar
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
from leak_crossover_check import gain
def limitW(s):
    def f(t):
        if t==0:return s*s
        bias=0 if s==0 else s/(2*np.tanh(s/(2*t)))-t
        return 4*bias*bias+8*t*t*(gain(np.arange(1,1+int(.75/t))*t)**2).sum()
    x=np.linspace(.00005,.75005,4097);v=np.array([f(t) for t in x])
    peaks=np.flatnonzero((v[1:-1]>=v[:-2])&(v[1:-1]>=v[2:]))+1
    values=[(s*s,0.)]
    for j in peaks:
        ans=minimize_scalar(lambda v:-f(v),bounds=(x[j-1],x[j+1]),method='bounded')
        values.append((-ans.fun,ans.x))
    return max(values)
def run(l,s,M,rtol=.00075):
    ell=s/l;loga=math.log1p(-ell) if ell else 0;B=.75;m=np.arange(1,M+1);coef=8*(l/(np.pi*m))**2; tail=8*B**2/M
    N=int(math.ceil(32/ell)) if ell else 1
    @lru_cache(None)
    def inverse(r):
        x=float(r)
        if not ell:return x,x
        if not r:return 0.,ell/2
        if r==1:return 1-ell/2,1.
        n=min(N,r.denominator);i=np.arange(1,n+1);den=-math.expm1(loga*n) if n==r.denominator else 1.
        dy=-ell**2*np.dot(np.exp(loga*(i-1)), ((r.numerator*i)%r.denominator)/r.denominator-.5)/den
        wid=ell**2*math.exp(loga*(r.denominator-1))/(-math.expm1(loga*r.denominator))
        return x+dy-wid,x+dy
    def ac_row(a,b):
        d=np.abs((m*((a+b)/2)+.5)%1-.5);tol=m*((b-a)/2)
        lo=np.maximum(0,d-tol); hi=np.minimum(B/l,d+tol);sel=lo<B/l
        return np.dot(coef[sel],(np.sin(np.pi*hi[sel])*gain(l*lo[sel]))**2)
    @lru_cache(None)
    def point(r):
        x=float(r);xl,xh=inverse(r);return ac_row(x,x)+4*l*l*max(abs(xl-x),abs(xh-x))**2
    count=0
    def ub(a,b):
        nonlocal count; count+=1
        aa,bb=float(a),float(b); t=min(ell/2,max(bb-inverse(a)[0],inverse(b)[1]-aa))
        return ac_row(aa,bb)+tail+4*l*l*(t+ell*math.exp(-31))**2
    # Symmetry under x->1-x reduces full service to [0,1/2], including endpoint caps.
    start,end=Fraction(0),Fraction(1,2);best=(max(point(start),point(end)),start)
    H=[(-ub(start,end),start,end)]
    while -H[0][0] > best[0]*(1+rtol):
        _,a,b=heapq.heappop(H);mid=(a+b)/2
        v=point(mid)
        if v>best[0]:best=(v,mid)
        for ll,rr in ((a,mid),(mid,b)):heapq.heappush(H,(-ub(ll,rr),ll,rr))
        if count>150000:break
    return best[0],-H[0][0],float(best[1]),count
if __name__=='__main__':
    with Path(__file__).with_name('leak-worst-check.csv').open('w',newline='') as fd:
        wr=csv.writer(fd);wr.writerow(['rate','scaled_leak','max_state_harmonic','scaled_finite_lower','scaled_finite_upper','best_density_witness','intervals_evaluated','limiting_sup','limiting_active_t'])
        for s in [0,.7023621707,1.5]:
            w,t=limitW(s)
            for l in [16,64,256]:
                out=run(l,s,8192);wr.writerow([l,s,8192,*out,w,t]);fd.flush();print(l,s,out,w,t,flush=True)
