"""An independent covariance and bounded-recursion check of the finite drift figure."""
from independent_clock import G
import numpy as np,csv,tempfile,ctypes,subprocess,math
from pathlib import Path
from scipy.fft import rfft,irfft
from scipy.special import roots_legendre
d=Path(__file__).resolve().parent;A=math.sqrt(2)/16;mu=.5+A;start=.173;pi=np.pi
def curve(N,phases,span):
 L=N/2;x,w=roots_legendre(18);edges=np.arange(49)/64
 f=((edges[:-1,None]+edges[1:,None])/2+x/128).ravel();w=np.broadcast_to(w[None,:]/128,(48,18)).ravel()
 fq=2*w*G(f)**2*(2*np.sin(pi*f/L))**2
 n=np.arange(0,int(L*span)+1);cw=np.cos(2*pi*n[:,None]*f/L)@fq/L;cw[1:]*=2
 out=np.zeros(len(phases));j=np.arange(N)
 for h,k in enumerate(cw):
  v=h*mu+A*np.sin(pi*h/N)/np.sin(pi/N)*np.cos(2*pi*(j[None,:]+phases[:,None]+(h+1)/2)/N)
  v=np.remainder(v,1);out+=k*2*np.mean(v*v-v+1/6,axis=1)
 return out
if __name__=='__main__':
 with tempfile.TemporaryDirectory() as t:
  p=Path(t);src=p/'f.c';so=p/'f.so';src.write_text('#include <math.h>\nvoid bits(int m,int g,long double R,long double mu,long double A,long double phi,double *ds){long double tau=2*acosl(-1.L),v=7.L/19;for(int n=1;n<m+g;n++){long double x=mu+A*cosl(tau*n/R+phi),y=v+x,w=y-floorl(y);ds[n+g]=2*(w-v);v=w;}v=7.L/19;for(int n=0;n>=-g;n--){long double x=mu+A*cosl(tau*n/R+phi),y=v-x,w=y-floorl(y);ds[n+g]=2*(v-w);v=w;}}');subprocess.run(['cc','-O2','-fPIC','-shared',str(src),'-lm','-o',str(so)],check=True);lib=ctypes.CDLL(str(so));lib.bits.argtypes=[ctypes.c_int,ctypes.c_int,*[ctypes.c_longdouble]*4,ctypes.POINTER(ctypes.c_double)]
  rows=[];ref=list(csv.DictReader(open(d/'clock_drift_check.csv')))
  for N in [16,32]:
   ph=(np.arange(1024)+.5)/1024;cv=curve(N,ph,64);q=(np.arange(1<<15)+.5)/(1<<15)
   for r in [r for r in ref if int(r['N0'])==N]:
    m=int(r['samples']);R=float(r['R']);l=R/2;e=float(r['integrated_drift_cells']); ex=np.mean(np.interp(start+e*q,ph,cv,period=1));g=math.ceil(80*l);s=np.zeros(m+2*g)
    lib.bits(m,g,R,mu,A,2*pi*start/N,s.ctypes.data_as(ctypes.POINTER(ctypes.c_double)));t=irfft(rfft(s)*G(l*np.fft.rfftfreq(len(s))),n=len(s))[g:g+m];v=np.mean(t*t)
    rows.append([N,m,e,R,ex,v,float(r['profile_reference']),float(r['finite_mse']),ex/float(r['profile_reference'])-1,v/float(r['finite_mse'])-1])
  with (d/'drift-independent.csv').open('w',newline='') as f:
   w=csv.writer(f);w.writerow('N0 M drift R synchronous_lag_arc independent_recursive primary_truncated_arc primary_finite arc_relative finite_relative'.split());w.writerows(rows)
  print('max corroboration gaps:',max(abs(r[-2]) for r in rows),max(abs(r[-1]) for r in rows))
