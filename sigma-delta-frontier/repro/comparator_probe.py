#!/usr/bin/env python3
"""Threshold-only vs input-additive dither: synthetic, ideal first-order loop.
q=1[u_prev + x + t >= 1]. Unperturbed feedback update u+=x-q.
All direct bits are checked against the exact transformed-state recurrence."""
import argparse,csv,math
from pathlib import Path
import numpy as np
from benchmark import response
NU=5/16
def structured(s,w):
    # Covariance of signed conditional mean state at shift s: a triangular
    # difference of two independent uniform errors convolved with 2 B2.
    # 2-node Gauss is exact for each polynomial piece; floats not intervals.
    neg=np.clip(-s,-w,0);pos=np.clip(1-s,0,w);v=np.zeros_like(s)
    for lo,hi in [(-w,neg),(neg,0),(0,pos),(pos,w)]:
      d=(hi-lo)/2;mid=(hi+lo)/2
      for sign in [-1,1]:
        y=mid+sign*d/np.sqrt(3);r=(s+y)%1
        v+=d*2*(r*r-r+1/6)*(w-abs(y))/w**2
    return v
def analytic(l,w):
    p=16*l+5;q=32*l;d=math.gcd(p,q);p//=d;q//=d
    i=np.arange(q);s=(p*i%q)/q;cv=structured(s,w)
    assert abs(cv[0]-(1-w)**2/3)<1e-13
    weight=np.fft.fft(cv).real/q
    f=np.fft.fftfreq(q)*l
    lines=np.sum(weight*(2*np.sin(np.pi*f/l)*response(f))**2)
    a,b=np.polynomial.legendre.leggauss(80);whole=0
    for lo,hi in [(0,.5),(.5,.75)]:
      y=(lo+hi)/2+(hi-lo)*a/2
      whole+=((hi-lo)/l)*np.dot(b,(2*np.sin(np.pi*y/l)*response(y))**2)
    raw=lines+(2*w/3)*whole
    corr=lines+((2*w-w*w)/3)*whole
    w0=np.fft.fft(2*(s*s-s+1/6)).real/q
    baseline=np.sum(w0*(2*np.sin(np.pi*f/l)*response(f))**2)
    m2=2/((2*np.pi)**2)*(2*np.sin(np.pi*NU/l)*np.sinc(2*w))**2
    return dict(L=l,width=w,x=p/q,raw_iid_threshold=raw,delta_corrected_iid_threshold=corr,undithered=baseline,coherent_part=lines,raw_white_variance=2*w/3,corrected_white_variance=(2*w-w*w)/3,exact_m2_raw_floor=m2,all_threshold_width_floor=2/((2*np.pi)**2)*(2*np.sin(np.pi*NU/l)*np.cos(2*np.pi*w))**2 if w<.25 else 0.,white_transfer=whole)
def rec(l,w,rep=24):
    # Rational x exact at non-dyadic lambda. t_0=0, u_0=v_0.
    T=256;guard=32;ns=(T+2*guard)*l
    Q=(32*l)*(1<<24);X=(16*l+5)*(1<<24);cap=round(Q*w/2)
    rng=np.random.Generator(np.random.PCG64(9834+int(1024*w)+l));v0=rng.integers(0,Q,rep,dtype=np.int64)
    t=rng.integers(-cap,cap+1,(ns,rep),dtype=np.int64);tp=np.vstack([np.zeros((1,rep),dtype=np.int64),t[:-1,:]])
    dt=t-tp;u=v0.copy();v=v0.copy();qq=np.empty((ns,rep),dtype=np.int8);bad=0;mis=0
    for n in range(ns):
      a=u+X+t[n];b=v+X+dt[n];o=(a>=Q);qv=(b>=Q)
      bad+=np.count_nonzero((a<0)|(a>=2*Q));mis+=np.count_nonzero(o!=qv)
      u+=X-Q*o;v=b-Q*qv;mis+=np.count_nonzero(u!=v-t[n]);qq[n]=o
    assert bad==mis==0
    def counts(ss):
      return np.diff(np.vstack([v0[None,:],ss+v0[None,:]])//Q,axis=0)
    n=np.arange(1,ns+1,dtype=np.int64)[:,None]
    qs=counts(n*(X+t[0]));qf=counts(n*X+np.cumsum(t,axis=0));q0=counts(n*X+np.zeros((1,rep),dtype=np.int64))
    for label,ee in [('threshold_raw',2*(X/Q-qq)),('threshold_delta_corrected',2*((X+dt)/Q-qq)),('input_static_matched',2*((X+t[0])/Q-qs)),('input_fresh_matched',2*((X+t)/Q-qf)),('none',2*(X/Q-q0))]:
      gain=response(np.fft.rfftfreq(ns,1/l));g=np.fft.irfft(np.fft.rfft(ee,axis=0)*gain[:,None],axis=0,n=ns)
      mse=np.mean(g[guard*l:(guard+T)*l]**2,axis=0)
      for r,d in enumerate(mse):yield dict(L=l,width=w,policy=label,record=r,center_samples=T*l,guard_samples_each=guard*l,input_denominator=Q,overload_count=bad,gauge_mismatch=mis,mse=d)
def main():
 z=argparse.ArgumentParser();z.add_argument('kind',choices=['spectral','records']);o=z.parse_args();rows=[]
 if o.kind=='spectral':rows=[analytic(l,w) for l in (16,32,63,100,159,320,635,1000,2000) for w in (1/64,1/32,1/16,1/8,1/4)]
 else:
  for l in (32,100,320):
   for w in (1/32,1/8):rows.extend(rec(l,w))
 with open('results/comparator_'+o.kind+'.csv','w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
if __name__=='__main__':main()
