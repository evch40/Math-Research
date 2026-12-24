"""Independent finite and continuous-lag validation of the stated clock-paper figure."""
import numpy as np, csv, math, tempfile, subprocess, ctypes
from scipy.fft import rfft, irfft
from scipy.special import expit, roots_legendre
from pathlib import Path
d=Path(__file__).resolve().parent
def G(x):
    x=np.abs(x);a=np.ones_like(x);a[x>=.75]=0;mask=(x>.5)&(x<.75);s=(x[mask]-.5)*4
    a[mask]=expit(1/s-1/(1-s));return a
def bern(c,d):
    d=abs(d); c=c%1
    if d<1e-13:return 2*(c*c-c+1/6)
    nodes=np.arange(math.ceil(c-d),math.floor(c+d)+1); q=(nodes-c)/d
    th=np.r_[0., np.sort(np.arccos(q[(q> -1)&(q<1)])),np.pi]
    lo,hi=th[:-1],th[1:];v=c-np.floor(c+d*np.cos((hi+lo)/2));delta=hi-lo
    return 2/np.pi*np.sum((v*v-v+1/6)*delta+(2*v-1)*d*(np.sin(hi)-np.sin(lo))+d*d*(delta/2+(np.sin(2*hi)-np.sin(2*lo))/4))
def lag(mu,A,R,span):
    lam=R/2; n=np.arange(math.ceil(lam*span)+1);cp=np.array([bern(h*mu,A*np.sin(np.pi*h/R)/np.sin(np.pi/R)) for h in n]);cp[1:]*=2
    x,w=roots_legendre(18);edges=np.arange(49)/64;f=(edges[:-1,None]+edges[1:,None])/2+x[None,:]/128; w=np.broadcast_to(w[None,:]/128,f.shape).ravel(); f=f.ravel()
    v=w*2*G(f)**2*(2*np.sin(np.pi*f/lam))**2
    return float(sum(np.sum(cp[i:i+128]*(np.cos(2*np.pi*n[i:i+128,None]*f[None,:]/lam)@v)) for i in range(0,len(n),128))/lam)
if __name__=='__main__':
    ref=list(csv.DictReader(open(d/'incommensurate_check.csv')));out=[]
    with tempfile.TemporaryDirectory() as t:
      p=Path(t); src=p/'f.c';so=p/'f.so';src.write_text('#include <math.h>\nvoid bits(int n,long double R,long double x,long double A,double *ds){long double v=7.L/19,tau=2*acosl(-1.L);for(int i=1;i<=n;i++){long double h=x+A*cosl(tau*i/R),y=v+h;int q=(y>=1);v=y-q;ds[i-1]=(double)(2*(h-q));}}');subprocess.run(['cc','-O2','-fPIC','-shared',str(src),'-lm','-o',str(so)],check=True);lib=ctypes.CDLL(str(so));lib.bits.argtypes=[ctypes.c_int,*[ctypes.c_longdouble]*3,ctypes.POINTER(ctypes.c_double)]
      for case in ['rational_min','quadratic_min']:
       A=math.sqrt(2)/16; m=.5+A+(0 if case=='rational_min' else math.sqrt(2)/128)
       for j in [16,32,64,128]:
        R=math.sqrt(3)*j;l=R/2;rows=[v for v in ref if v['bias']==case and float(v['R'])==R]; crop=math.ceil(100*l)
        for L in [2**18,2**20]:
         v=np.zeros(L);lib.bits(L,R,m,A,v.ctypes.data_as(ctypes.POINTER(ctypes.c_double)));c=irfft(rfft(v)*G(l*np.fft.rfftfreq(L)))[crop:-crop]; a=float(c@c/len(c));b=float(next(z['mse'] for z in rows if z['setting']==str(L)));out.append([case,R,'independent C bounded recursion',L,a,b,a/b-1])
        for span in [32,64]:
         a=lag(m,A,R,span);b=float(next(z['mse'] for z in rows if z['setting'].startswith(str(span)+' units')));out.append([case,R,'analytic lag arcs',span,a,b,a/b-1])
    with (d/'clock-independent.csv').open('w',newline='') as f:
      w=csv.writer(f);w.writerow(['case','R','method','setting','independent_mse','original_mse','relative_difference']);w.writerows(out)
    for method in sorted({r[2] for r in out}):
      a=[abs(r[-1]) for r in out if r[2]==method];print(method,'max rel',max(a))
