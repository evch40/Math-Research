"""Continuous rate-mean and finite-record checks; rates use the dimensionless R=P*lambda."""
from pathlib import Path
from ctypes import CDLL, c_double, c_longdouble, c_int64, POINTER
from math import pi, sqrt
import subprocess, tempfile, csv
import numpy as np
from scipy.integrate import quad
from scipy.special import jv
from scipy.fft import rfft
from dc_cusp_check import gain
base=Path(__file__).resolve().parent
P=2.; A=1/8; mu=(sqrt(5)-1)/2
# Physical G is a smooth bump, flat on [-1/2,1/2], supported on [-1,1].
def Q(k):return k*k*gain(k/P)**2

def geometry(M):
    m=[]; h=[]
    for i in range(1,M+1):
        hh=np.arange(np.ceil(i*(mu-A)),np.floor(i*(mu+A))+1,dtype=int)
        h.extend(hh); m.extend([i]*len(hh))
    m=np.array(m); h=np.array(h); b=h-m*mu; C=np.sqrt((m*A)**2-b*b); a=np.arccos(b/(m*A)); c=C-b*a
    return m,b,C,a,c

def pred(R,s):
    m,b,C,a,c=s; z=R*b; t=np.floor(z)-z; result=0.
    for l in range(-2,4):
        dx=t+l
        result+=np.sum(Q(dx)*np.cos(R*c-a*dx-pi/4)**2/(m*m*C))
    return float(16/pi*result/P**3) # lambda^3 E

def mean(s):
    m,b,C,a,c=s; iq=2*quad(lambda v:v*v*gain(v)**2,0,1,points=[.5],epsabs=1e-14)[0]
    return 8/pi*iq*float(np.sum(1/(m*m*C)))

def fullB(R,M):
    # All in-band k near integer h; extend h two steps beyond each turning endpoint.
    # Omitted h have order at least R beyond Z; numerical check by one extra collar below.
    return bessel(R,M,2)

def bessel(R,M,extra):
    sm=0.; mm=[];hh=[]
    for m in range(1,M+1):
        h=np.arange(int(np.floor(m*(mu-A)))-extra,int(np.ceil(m*(mu+A)))+extra+1)
        mm.extend([m]*len(h));hh.extend(h)
    m=np.asarray(mm); b=np.asarray(hh)-m*mu; z=R*b; k0=np.floor(z).astype(np.int64)
    Z=pi*m*A/np.sin(pi/R)
    for l in range(-2,4):
        k=k0+l; u=k-z; passband=np.abs(u)<P
        m1=m[passband]; u1=u[passband]
        sm+=np.sum((np.sin(pi*u1/R)*gain(u1/P)*jv(k[passband],Z[passband])/m1)**2)
    return 8/pi**2*(R/P)**3*float(sm)

def rec(R,n,lib):
    u=np.empty(n); margin=float(lib.ranktwo_trace(n,c_longdouble(R),c_longdouble(mu),c_longdouble(A),u.ctypes.data_as(POINTER(c_double))))
    # Circular first difference replaces at most one reset-boundary residual sample;
    # exact time mean of the reconstructed *periodized* record, not infinite-orbit power.
    j=np.arange(1,int(n*P/R)+1); z=rfft(u)[j]/n
    return (R/P)**3*float(8*np.sum((abs(z)*np.sin(pi*j/n)*gain(R/P*j/n))**2)),margin

def save(name,head,rows):
    with (base/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(head);w.writerows(rows)

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as d:
        so=Path(d)/'trace.so';subprocess.run(['cc','-O2','-shared','-fPIC',str(base/'ranktwo_trace.c'),'-lm','-o',str(so)],check=True)
        lib=CDLL(str(so));lib.ranktwo_trace.argtypes=[c_int64,c_longdouble,c_longdouble,c_longdouble,POINTER(c_double)];lib.ranktwo_trace.restype=c_longdouble
        a=[]
        for j in [31,67,101,137,211,353]:
            R=j+sqrt(2)/7; b48=fullB(R,48);b96=fullB(R,96);b192=fullB(R,192);b384=fullB(R,384);diff=abs(b96-bessel(R,96,3));v1,_=rec(R,2**18,lib);v2,mg=rec(R,2**20,lib)
            a.append([R,b48,b96,diff,pred(R,geometry(96)),v1,v2,mg,b192,b384])
        save('ranktwo-traces.csv',['R','Bessel_M48','Bessel_M96','added_exterior_collar_difference','AP_profile_M96','recursive_2^18','recursive_2^20','min_float_decision_margin','Bessel_M192','Bessel_M384'],a)
        print('recursive rows',[(round(r[0],2),round(r[2],5),round(r[5],5),round(r[6],5)) for r in a])
    b=[]
    rng=np.random.default_rng(20261224)
    for M in [16,32,64]:
        s=geometry(M);av=mean(s); rates=rng.uniform(1e5,1e7,1024)
        ps=np.array([pred(R,s) for R in rates]);sel=rates[:12];
        err=[fullB(R,M)-pred(R,s) for R in sel]
        b.append([M,av,float(ps.mean()),float(ps.std(ddof=1)/sqrt(len(ps))),*np.quantile(ps,[0,.1,.5,.9,1]),max(abs(np.array(err)))])
    save('ranktwo-rate-mean.csv',['M','analytic_continuous_mean','MC_mean','MC_SE','sample_min','q10','q50','q90','sample_max','max_abs_Bessel_vs_AP_12_rates'],b)
    print('rate means',b)
