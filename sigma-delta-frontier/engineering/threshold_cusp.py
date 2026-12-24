"""Independent exact finite-period, Haar-reset covariance check of paired-threshold DC cusps."""
from recurrence_check import np,math,save
from clock_law_check import gg
from scipy.integrate import quad
from scipy.fft import rfft
def slope(L,lam):
    def f(nu):return float(gg(np.array([2*nu]))[0])**2 * (np.sinc(nu/lam)/np.sinc(L*nu/lam))**2
    return 8/(lam*L)*quad(f,0,.75,points=[.5],epsrel=2e-14,epsabs=1e-14)[0]
def calc(K,lam,q,sign,perm):
    L=2*K;ii=np.arange(K)
    if perm=='reverse':ii=ii[::-1]
    if perm=='scrambled':ii=np.random.default_rng(20261224).permutation(K)
    taps=np.repeat((ii+.5)/(2*K)-.25,2); h=np.arange(q);hd=((h%2)/2+sign*h/q)%1
    cov=np.zeros(q)
    for n in range(L):
        v=(hd+taps[n]-taps[(n-h)%L])%1
        cov+=2/L*(v*v-v+1/6)
    per=rfft(cov).real/q
    j=np.arange(1,int(.75*q/lam)+1);nu=lam*j/q
    return float(2*np.sum(per[j]*(2*np.sin(np.pi*j/q)*gg(2*nu))**2))
if __name__=='__main__':
    out=[]
    for K,lam in [(2,32),(4,32),(8,64),(16,128)]:
        L=2*K;c=slope(L,lam)
        for fact in [2,4,16,64]:
            q=lam*L*fact
            for sign in [-1,1]:
                d=sign/q
                for perm in ['identity','reverse','scrambled']:
                    act=calc(K,lam,q,sign,perm);lin=c*abs(d);sec=lin-4*d*d
                    out.append([K,lam,q,sign,perm,c,lin,sec,act,(act-sec)/lin])
    save('threshold-cusp.csv',['K','lambda','detuning_denominator','sign','fixed_permutation','slope','linear_prediction','two_term_prediction','finite_Haar_steady_state','residual_divided_by_linear'],out)
    for f in [2,4,16,64]:
        v=[r for r in out if r[2]==2*r[0]*r[1]*f]
        print('lambda L |d|',1/f,'max abs remainder / linear',max(abs(r[-1]) for r in v))
