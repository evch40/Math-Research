#!/usr/bin/env python3
"""Static-code ensembles, negative controls and behavioral impairments (synthetic)."""
import csv, sys, math, argparse
from pathlib import Path
import numpy as np
from benchmark import table,P,Q,finite,rows_csv,response
def ensemble(o):
    # Fixed-point hardware regression. 40 fractional bits; no bit claims
    # for unrounded physical input in this experiment (certified reference separate).
    F=40; U=1<<F
    def run(L,c,J,H,mode,rep=96,K=24,g=4):
        t0=table(P*L,c)
        andiv=lambda n,d:(n+d//2)//d
        x=np.array([andiv(w,Q//U) for w in t0],dtype=np.int64)
        if mode=='attack':
            # normalized constant = 1/2+c/L, c=5/32 grid-approximation;
            # no asymptotic irrational claim from the finite Q40 model
            x[:]=andiv((16*L+5)*U,32*L)
        # Koffset = width J/8; offsets centered on zero, negative included.
        lo=-(J//16); codes=np.arange(lo,lo+J//8)
        rng=np.random.default_rng(128877+L+J+H)
        if mode=='exhaust': d,z=np.meshgrid(codes,np.arange(H));d=d.ravel();z=z.ravel()
        elif mode=='attack': d=codes.copy();z=np.zeros(len(d),dtype=np.int64)
        elif mode=='base': d=np.zeros(rep,dtype=np.int64);z=rng.integers(H,size=rep)
        else: d=rng.choice(codes,size=rep);z=rng.integers(H,size=rep)
        if mode=='fixed_reset': z.fill(0)
        d=d.astype(np.int64);z=z.astype(np.int64)
        Kall=K+2*g; n=Kall*len(x);fftT=P*Kall;M=4*fftT
        k=np.arange(int(.75*fftT)+1);gain=response(k/fftT)
        allrows=[]
        for h0 in range(0,len(d),96):
            dd=d[h0:h0+96];zz=z[h0:h0+96]
            dq=dd*(U//J);v=zz*(U//H); ys=np.empty((len(dd),n),np.int8)
            for i in range(n):
                v+=x[i%len(x)]+dq
                a=v>=U;v-=U*a;ys[:,i]=2*a.astype(np.int8)-1
            e=(2*np.tile(x,Kall)/U-1)[None,:]+2*dq[:,None]/U-ys
            f=np.fft.rfft(e,axis=1)[:,k]/n
            Y=np.zeros((len(dd),M//2+1),complex);Y[:,k]=f*gain
            y=np.fft.irfft(Y,n=M,axis=1)*M
            mse=np.mean(y[:,4*g*P:4*(g+K)*P]**2,axis=1)
            for i,vv in enumerate(mse):
                allrows.append(dict(case=c,L=L,J=J,H=H,offset_count=len(codes),mode=mode,
                         seed_row=h0+i,d=int(dd[i]),z=int(zz[i]),Qbits=F,K=K,guard=g,mse=float(vv)))
        return allrows
    def gen():
      for L in [16,25,40,63,100,159,252,400,635]:
        J=1<<(L-1).bit_length();H=J
        for c in ['biased','r2','multitone']:
           for m in ('base','fixed_reset','random'):
              yield from run(L,c,J,H,m)
        yield from run(L,'biased',J,H,'attack')
        if L in (16,40,100):yield from run(L,'biased',J,H,'exhaust')
    rows_csv(Path(o)/'ensemble.csv',gen())
def impaired(o):
    # Signed recursion u <- leak*u + gain*(f+Dinput-q), q = sign(leak*u +
    # gain*(f+Dinput) - threshold [+ comparator noise]); quantizer DAC ideal.
    # Random perturbations independent between samples, common seed per L across cases.
    configs=[('ideal',0),('threshold',.03),('leak',.001),('gain',.01),('dac_gain',.001),
             ('aperture',.01),('analog_noise',.001),('comparator_noise',.01),
             ('quant_coeff',6),('dac_cal',.001),('overload',1.1)]
    def gen():
        for L in (27,56,113,229,461):
          for d in (0,math.sqrt(2)/128): # normalized offsets D
            K=24;g=4; N=P*L; n=(K+2*g)*N
            rng=np.random.default_rng(93204+L)
            sampled=np.arange(1,n+1)/L;phi=2*np.pi*sampled/P
            f=math.sqrt(2)*(1-np.cos(phi))/8
            jtr=rng.normal(size=n);noise=rng.normal(size=n);comp=rng.normal(size=n)
            for kind,p in configs:
                target=f.copy(); actual=f.copy()
                if kind=='aperture':actual=math.sqrt(2)*(1-np.cos(phi+2*np.pi*p*jtr/(P*L)))/8
                if kind=='analog_noise':actual+=p*noise
                if kind=='quant_coeff':actual=np.round(actual*2**p)/2**p
                if kind=='overload':target=f*p/f.max();actual=target.copy()
                actual+=2*d+(p if kind=='dac_cal' and d!=0 else 0)
                leak=1-(p if kind=='leak' else 0)
                gain=1-(p if kind=='gain' else 0)
                feedback=1+(p if kind=='dac_gain' else 0)
                th=(p if kind=='threshold' else 0)+ (p*comp if kind=='comparator_noise' else np.zeros(n))
                q=np.empty(n,np.int8);u=-.1875; umax=abs(u)
                for i in range(n):
                    a=leak*u+gain*actual[i]; q[i]=1 if a>=th[i] else -1
                    u=a-gain*feedback*q[i];umax=max(umax,abs(u))
                e=target+2*d-q
                yield dict(L=L,delta=d,kind=kind,parameter=p,K=K,guard=g,
                           mse=finite(e,L,K,g),umax=umax,input_over_fraction=float(np.mean(abs(actual)>1)))
    rows_csv(Path(o)/'impairment.csv',gen())
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',default='results');a.add_argument('--task',choices=['ensemble','impaired'],required=True)
    v=a.parse_args();{'ensemble':ensemble,'impaired':impaired}[v.task](v.out)
