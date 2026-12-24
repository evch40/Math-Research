"""Compare exact continuous-pulse mode windows, independent lag covariance, and finite digital pulse words."""
import math,csv
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.fft import rfft
from clock_law_check import gg
P=Path(__file__).resolve().parent
def spec(lam,x,eta,M):
    grid=np.linspace(-.75,.75,24577);tr=(2*np.sin(np.pi*grid/lam)*gg(2*grid))**2
    ant=cumulative_simpson(tr,x=grid,initial=0)/lam; total=ant[-1]
    def primitive(y):return np.interp(lam*y,grid,ant,left=0.,right=total)
    s=0.
    for m in range(1,M+1):
        u=m*eta; k=math.floor(u+Fraction(1,2));r=abs(float(u-k));z=float((m*x+Fraction(k,2))%1);z=z-round(z)
        if not r:
            val=(2*np.sin(np.pi*z)*gg(np.array([2*lam*z]))[0])**2
        else:
            w=0. if r==.5 else np.pi*r/np.tan(np.pi*r)
            rect=sum(primitive(z+r/2-j)-primitive(z-r/2-j) for j in [-1,0,1])
            val=(1-w)*total+w*rect/r
        s+=2/np.pi**2/m**2*val
    return s
def lag(lam,x,eta,span,H=None):
    y=np.linspace(-.75,.75,4097); w=(2*np.sin(np.pi*y/lam)*gg(2*y))**2/lam;rb=w*(1.5/4096)
    N=int(lam*span);h=np.arange(N+1);kernel=np.zeros(N+1)
    for i in range(0,N+1,128):kernel[i:i+128]=np.cos(2*np.pi*h[i:i+128,None]*y[None,:]/lam)@rb
    cv=np.zeros(N+1);cv[0]=1/3;xx=float(x);e=float(eta)
    def bern(v):
        u=v%1
        return 2*(u*u-u+1/6)
    if H:a=np.arange(H,dtype=np.int64)
    for j in range(1,N+1):
        if H:
            q,r=divmod(j*a,H); d=j*xx+(q-j/2)*e
            cv[j]=np.mean((1-r/H)*bern(d)+(r/H)*bern(d+e))
        else:
            z=bern(j*xx+(np.arange(j+1)-j/2)*e)
            cv[j]=(sum(z)-.5*(z[0]+z[-1]))/j
    return kernel[0]*cv[0]+2*kernel[1:]@cv[1:]
def literal(lam,x,eta,H,count,seed):
    # Actual finite-grid slope, intercept and reset; sum through full rational orbit, not a padded record.
    rng=np.random.default_rng(seed);a=eta.numerator;q=eta.denominator;out=[]
    den=math.lcm(x.denominator,2*q)
    xcode=x.numerator*(den//x.denominator); dv=a*(den//(2*q))
    for _ in range(count):
        p,u=rng.integers(0,H,size=2);reset=int(rng.integers(q))*(den//q)
        hsum=(H*xcode+(2*int(p)-H)*dv)%den
        period=H*(den//math.gcd(hsum,den)); n=np.arange(period,dtype=np.int64)
        cnt=(int(u)+n*int(p))//H; v=(reset+n*xcode+(2*cnt-n)*dv)%den /den
        j=np.arange(1,int(.75*period/lam)+1,dtype=np.int64)
        ft=rfft(2*v-1)[j]/period
        val=2*np.sum((abs(ft)*2*np.sin(np.pi*j/period)*gg(2*lam*j/period))**2)
        out.append(val)
    vals=np.array(out);return vals.mean(),vals.std(ddof=1)/np.sqrt(count),*np.quantile(vals,[.5,.9,1])
if __name__=='__main__':
    out=[]
    for l in [16,32,64,128]:
        w=Fraction(1,8);qneed=max(1/w,1+l*w);q=8;p=1
        for aa,bb in [(1,8),(1,9),(2,17),(3,26),(5,43)]:
            if bb>=qneed:p,q=aa,bb;break
        eta=Fraction(p,q);x=Fraction(1,2)+Fraction(1,8*l)
        H=2**math.ceil(math.log2(max(8*l,l*(1+l/8))))
        b=[spec(l,x,eta,m) for m in [128,512,2048]]
        c=[lag(l,x,eta,s) for s in [12,32]]
        f=lag(l,x,eta,32,H);v=literal(l,x,eta,H,1024,20261224+l)
        row=[l,p,q,H,float(x),*b,*c,f,*v];out.append(row);print(l,row[5:])
    with (P/'pulse-density-check.csv').open('w',newline='') as f:
        cw=csv.writer(f);cw.writerow(['lambda','eta_num','eta_den','digital_H','constant_input','mode_M128','mode_M512','mode_M2048','continuous_lag_span12','continuous_lag_span32','digital_AU_Haar_reset_lag_span32','literal_full_period_mean_1024_finite_seeds','literal_SE','literal_median','literal_q90','literal_max']);cw.writerows(out)
