"""Moderate quantiles of finite-M whole-row clock powers and their explicit action-law model."""
from recurrence_check import np,math,Fraction,b,A,P,E,rows,save
from scipy.special import jv,expit
from scipy.stats import wasserstein_distance,ks_2samp
XI=(0.,.25,.5); MS=(3,6,12)
def gg(k):
    z=np.abs(k)/P; result=np.ones_like(z);result[z>=.75]=0.;mask=(z>.5)&(z<.75)
    w=4*(z[mask]-.5);result[mask]=expit(1/w-1/(1-w));return result
def simulated(t,aa,split=False):
    out={};su={x:np.zeros(len(t)) for x in XI}
    for m in range(1,max(MS)+1):
        h,s,sp,a=rows(m);mt=m*t;kap0=mt-np.rint(mt)
        if len(h):
            actions=np.stack([aa[(m,int(z)) if split else Fraction(int(z),m)] for z in h],axis=1)
            for j in [-1,0,1]:
                kap=j+kap0; k=kap[:,None]; amp=1/np.sqrt(m*sp)
                first=amp*E(m*actions-1/8-k*s)
                second=amp*E(m*(t[:,None]-actions)+1/8-k*(1-s))
                for x in XI:
                    v=(first+second)@E((.5+x)*h)
                    su[x]+=8/P**3*(kap*gg(kap)*abs(v)/m)**2
        if m in MS:
            for x in XI:out[x,m]=su[x].copy()
    return out
def montecarlo(n,seed,split=False):
    rng=np.random.default_rng(seed);t=rng.random(n);aa={}
    for m in range(1,max(MS)+1):
        for h in rows(m)[0]:
            r=(m,int(h)) if split else Fraction(int(h),m)
            if r not in aa:aa[r]=rng.random(n)
    return simulated(t,aa,split)
def finiteclock(n):
    su={x:np.zeros(len(n)) for x in XI};out={}
    for m in range(1,max(MS)+1):
        # extra h at least two cells beyond the classical turning extrema
        h=np.arange(math.floor(m*(b-A))-2,math.ceil(m*(b+A))+3); v=n*m*b;i=np.rint(v).astype(np.int64);Z=np.pi*m*A/np.sin(np.pi/n)
        for j in [-1,0,1]:
            k=v-i+j
            J=np.sqrt(n[:,None])*jv(j-i[:,None]+n[:,None]*h,Z[:,None])
            for x in XI:
                a=J@E((.5+x)*h)
                su[x]+=8/P**3*(n/np.pi*np.sin(np.pi*k/n)*gg(k)*abs(a)/m)**2
        if m in MS:
            for x in XI:out[x,m]=su[x].copy()
    return out
if __name__=='__main__':
    mc=montecarlo(65536,20261224);mc2=montecarlo(65536,20261225);wrong=montecarlo(65536,20261224,True);output=[]
    for first in [2048,32768,524288]:
        nn=np.arange(first,first+8192);real=finiteclock(nn)
        for x in XI:
            for m in MS:
                a=real[x,m];v=mc[x,m];v2=mc2[x,m];qs=np.quantile(v,[.1,.5,.9,.99])
                output.append([first,len(nn),x,m,a.mean(),v.mean(),wasserstein_distance(a,v),wasserstein_distance(v,v2),ks_2samp(a,v).statistic,*(np.mean(a<=q) for q in qs),*qs,wasserstein_distance(a,wrong[x,m]),ks_2samp(a,wrong[x,m]).statistic])
    save('clock-law-moderate.csv',['first_integer','number_clocks','trigger','M','clock_mean','independent_Haar_mean','Wasserstein_1_clock_vs_Haar','Wasserstein_1_two_Haar_batches','Kolmogorov_clock_vs_Haar','clock_CDF_at_Haar_q10','clock_CDF_at_Haar_q50','clock_CDF_at_Haar_q90','clock_CDF_at_Haar_q99','Haar_q10','Haar_q50','Haar_q90','Haar_q99','W1_vs_incorrect_independent_per_m_h','KS_vs_incorrect_independent_per_m_h'],output)
    for m in MS:
        rr=[r for r in output if r[3]==m];print('M',m,'W1 range',min(r[6] for r in rr),max(r[6] for r in rr),'KS range',min(r[8] for r in rr),max(r[8] for r in rr),'cdf discrepancy',max(abs(r[c]-q) for r in rr for c,q in [(9,.1),(10,.5),(11,.9),(12,.99)]),'relative means',min(r[4]/r[5]-1 for r in rr),max(r[4]/r[5]-1 for r in rr))
