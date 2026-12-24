#!/usr/bin/env python3
"""Fixed-time averaged constant-level experiment: arbitrary joint offset/reset law,
no Haar reset or pulse. Finite differentiated kernel and piecewise polynomial
integral over ALL constants in the chosen interval. Synthetic only."""
import math,csv,sys
import numpy as np
from scipy.signal import correlate
from scipy.special import spherical_jn
from benchmark import response
def stencil(l,t,guard,period):
    f=np.fft.rfftfreq(l*period,1/l); gt=np.fft.irfft(response(f),n=l*period)*l
    j=np.arange(l*(t-guard),l*(t+guard)+1);p=l*t-j
    return j,(2/l)*(gt[p%len(gt)]-gt[(p-1)%len(gt)])
def additive(n,l,w,path,sgn):
    time=n/l
    if path=='silent':d=0.*n;z=.5
    elif path=='held':d=(w/2)*np.where(np.sin(.7+time**2/17+sgn*.4*time)>=0,1.,-1.);z=.375 if sgn==1 else .875
    else:d=(w/2)*np.sin(2*np.pi*(time/5+time**2/37)+sgn*.8);z=.8125 if sgn==1 else .25
    cs=np.cumsum(d); k=np.searchsorted(n,0); return cs-cs[k],z
def calc(l,t,w,path,sgn,g,period):
    j,c=stencil(l,t,g,period)
    ind=np.arange(min(j[0],0),max(j[-1],0)+1)
    full,z=additive(ind,l,w,path,sgn);a0=z+full[j-ind[0]]
    wid=min(.25,1.75*(w+1/l));left=.5-wid;right=.5+wid
    br=[];jump=[]
    for n,u,cc in zip(j,a0,c):
      if not n or cc==0:continue
      lo,hi=sorted((left*n+u,right*n+u));b=(np.arange(math.floor(lo)+1,math.ceil(hi))-u)/n
      b=b[(b>left)&(b<right)]
      if len(b):br.append(b);jump.append(np.full(len(b),-np.sign(n)*cc))
    br=np.concatenate(br) if br else np.empty(0);jump=np.concatenate(jump) if jump else np.empty(0)
    order=np.argsort(br,kind='stable');br=br[order];S=np.r_[0,np.cumsum(jump[order])]
    b=np.r_[left,br,right];xp=(left+b[1])/2
    base=np.dot(c,np.remainder(j*xp+a0,1)-.5);slope=np.dot(j,c)
    def density(x):
      y=(x-.5)/wid;return 15*(1-y*y)**2/(16*wid)
    ans=0.;g0,g1=np.polynomial.legendre.leggauss(4)
    for i in range(0,len(S),2**16):
      k=min(i+2**16,len(S));lo=b[i:k];hi=b[i+1:k+1];half=(hi-lo)/2;mid=(hi+lo)/2
      for v,ww in zip(g0,g1):
        x=mid+v*half;h=base+slope*(x-xp)+S[i:k];ans+=ww*np.dot(half,density(x)*h*h)
    out=[]
    for size in (256,4096,65536):
      x=left+(np.arange(size)+.5)/size*(right-left)
      h=base+slope*(x-xp)+S[np.searchsorted(br,x,'right')]
      out.append(np.mean(density(x)*h*h)*(right-left))
    y=c*np.exp(4j*np.pi*a0);v=correlate(y,y,method='fft')[len(y)-1:];k=np.arange(len(y))
    tt=4*np.pi*wid*k[1:];chi=15*spherical_jn(2,tt)/tt**2
    em2=(v[0].real+2*np.dot(v[1:].real,chi))/(4*np.pi)**2
    return dict(L=l,t=t,width=w,policy=path,component=sgn,reset=z,prior_halfwidth=wid,cutoff=g,kernel_fft_period=period,breakpoints=len(br),integrated_mse=ans,isolated_m2=em2,grid256=out[0],grid4096=out[1],grid65536=out[2],scaled_mse=ans*l*l*(1+l*w),single_t_input_at_center=(np.dot(c,np.remainder(.5*j+a0,1)-.5))**2)
def main():
 rows=[]
 for l in (16,32,64,128):
  for t in (0,2,8,16):
   if l==128 and t not in (2,8):continue
   for w,path in [(0,'silent'),(1/32,'chirp'),(1/8,'held')]:
    for sg in ((1,) if path=='silent' else (-1,1)):
     for g,per in ((8,256),(16,512)):
      rows.append(calc(l,t,w,path,sg,g,per))
 with open('results/constant_prior.csv','w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
if __name__=='__main__':main()
