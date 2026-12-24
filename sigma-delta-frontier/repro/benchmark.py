#!/usr/bin/env python3
"""Independent first-order one-bit benchmark. All data are simulations, not measurements."""
import argparse,csv,sys,time,json,platform,hashlib,math
from functools import lru_cache
from pathlib import Path
import numpy as np, scipy, mpmath
from mpmath import iv
P=8; BITS=112; Q=1<<BITS; iv.dps=75
CASES=('biased','offset','unbiased','r2','r3','rational','near','multitone')
def value(k,c,ctx):
    R=ctx.sqrt(2); a=ctx.mpf(1)/2
    if c=='biased': return a+R*(1-k)/16
    if c=='offset': return a+R*((1-k)/16+ctx.mpf(1)/128)
    if c=='unbiased': return a+R*k/16
    if c=='r2': return a+R*(1-k)**2/32
    if c=='r3': return a+R*(1-k)**3/64
    if c=='rational': return a+(1-k)/16
    if c=='near': return a+(ctx.mpf(1)/16+R/2**36)*(1-k)
    if c=='multitone': return a+R*k/16+(2*k*k-1)/25
    raise ValueError(c)
@lru_cache(None)
def table(N,c):
    t=[]
    for i in range(1,N+1):
        x=value(iv.cos(2*iv.pi*i/N),c,iv)*Q
        b=int((x+iv.mpf('0.5')).mid)
        assert x.a>=b-iv.mpf('0.5') and x.b<=b+iv.mpf('0.5'), (c,i,N)
        t.append(b)
    return t
def state_record(t,K,z):
    # z is exactly a scaled initial state. No floats in decisions.
    v=z; N=len(t); u=np.empty(N*K,dtype=np.int8); margin=Q
    for b in range(K):
        for j,x in enumerate(t):
            a=v+x-Q; margin=min(margin,abs(a))
            one=(a>=0); u[b*N+j]=2*one-1
            v=a if one else a+Q
    return u,margin
def response(f,stop=.75):
    # C-infinity step, including endpoint plateaus without division by zero
    v=(abs(f)-.5)/(stop-.5); y=np.zeros_like(f,dtype=float); y[v<=0]=1.
    m=(v>0)&(v<1); t=v[m]
    with np.errstate(over='ignore'): y[m]=1/(1+np.exp(1/(1-t)-1/t))
    return y
def finite(err,L,K,guard,stop=.75,density=4):
    # Exact periodic Fourier synthesis onto a uniform dense physical-time grid;
    # protect analysis core from circularly joined record seams by guard periods.
    F=np.fft.rfft(err)/len(err); T=P*(K+2*guard); M=density*T
    k=np.arange(int(stop*T)+1); band=k/T
    Y=np.zeros(M//2+1,complex); Y[k]=F[k]*response(band,stop)
    out=np.fft.irfft(Y,n=M)*M
    s=guard*P*density;e=s+K*P*density
    return float(np.mean(out[s:e]**2))
def direct(c,L,K,g,z=(7,19),stops=(.75,1.),dens=(4,)):
    N=P*L;t=table(N,c); zi=Q*z[0]//z[1]; q,margin=state_record(t,K+2*g,zi)
    # For the offset case the error is against its shifted input: subtracting
    # 2*delta from both reconstructed output and target gives identical error.
    one=np.array([2*(x/Q)-1 for x in t]); err=np.tile(one,K+2*g)-q
    for stop in stops:
      for ds in dens:
        yield dict(case=c,L=L,N=N,K=K,g=g,z=f'{z[0]}/{z[1]} floor-to-Q',stop=stop,density=ds,
                   mse=finite(err,L,K,g,stop,ds),minmargin_q=margin,
                   bits_certified=(2*margin>len(q)),digest=hashlib.sha256(q.tobytes()).hexdigest())
def coeff(c,L,M,stop=.75):
    N=P*L;t=table(N,c); s=[0]
    for x in t:s.append(s[-1]+x)
    A=s[-1]; j=np.arange(N)
    base=np.array([((N*s[i]-i*A)%(N*Q))/(N*Q) for i in j.tolist()])
    energy=0.; line=0.; partial={}
    for m in range(1,M+1):
        B=np.fft.fft(np.exp(2j*np.pi*(m*base%1)))/N
        ma=m*A; l0=-(ma//Q); rem=(ma%Q)/Q
        k=np.arange(-math.ceil(stop*P)-1,math.ceil(stop*P)+1)
        v=(rem+k)/P
        weight=8/(math.pi*m)**2 * np.sin(np.pi*v/L)**2*response(v,stop)**2
        ee=weight*np.abs(B[(int(l0)+k)%N])**2
        energy+=sum(ee)
        if m==2: line=float(abs(B[(int(l0)+1)%N]))
        if m in (16,64,256,1024,M):partial[m]=energy
    # For fixed-point waveform the exact infinite-time fixed-state orbit can
    # be rational. This spectral expression is a Z-ensemble; it approximates
    # irrational physical ideal input for bounded retained harmonics only.
    return partial,line
def rows_csv(path,rows):
    rows=list(rows); assert rows
    with open(path,'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print(path,len(rows),flush=True)
def bench(o):
    p=Path(o);p.mkdir(exist_ok=True);t0=time.time()
    Ls=[12,19,27,39,56,79,113,161,229,327,461,653,929]
    def drows():
        for c in CASES:
            for L in Ls:
                K=96 if L<=461 else 48
                yield from direct(c,L,K,4)
    rows_csv(p/'direct.csv',drows())
    def srows():
        for c in ('biased','offset','r2','r3','near','multitone'):
            for L in Ls:
                a,line=coeff(c,L,1024)
                for m,v in a.items():yield dict(case=c,L=L,N=L*P,M=m,stop=.75,mse=v,line2=line)
    rows_csv(p/'spectral.csv',srows())
    def records():
        for c in ('biased','near','rational','unbiased','offset'):
         for K in (4,16,64,256):
          for z in ((1,16),(7,19),(13,16)):
           for g in (2,8):
            yield from direct(c,79,K,g,z,(.75,),(4,8))
    rows_csv(p/'finite.csv',records())
    (p/'environment.json').write_text(json.dumps(dict(python=sys.version,numpy=np.__version__,
               scipy=scipy.__version__,mpmath=mpmath.__version__,platform=platform.platform(),
               elapsed_seconds=time.time()-t0),indent=2)+'\n')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--out',default='results');bench(a.parse_args().out)
