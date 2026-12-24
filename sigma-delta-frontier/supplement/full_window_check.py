#!/usr/bin/env python3
"""Deterministic finite-grid diagnostic for the actual CT expanded-filter pulse.
Numerics only: cyclic padding and continuum-time trapezoidal integration, not
an interval-arithmetic certificate. NumPy, SciPy and mpmath; no downloads.
"""
import argparse, csv, sys
import numpy as np
from scipy.fft import rfft, irfft, next_fast_len
from scipy.integrate import quad
from scipy.special import expit,gamma
import mpmath as mp
mp.mp.dps=60
P=4
eta=mp.sqrt(2)/8
mu=mp.mpf('.5')+eta
d=3
C=2*mp.gamma(mp.mpf(1)/d)*mp.cos(mp.pi/(2*d))/(d*(2*mp.pi*eta*(2*mp.pi**2)/d)**(mp.mpf(1)/d))
def phase(L):
    return mp.frac(P*L*mu)
def F(z):
    return float(-C*mp.im(mp.polylog(1+mp.mpf(1)/d,mp.exp(4j*mp.pi*z)))/(mp.pi*2**(1+mp.mpf(1)/d)))
def response(f):
    """Real even C-infty flat-top, zero beyond one, unit on [-1/2,1/2]."""
    t=np.asarray(f,dtype=float);a=np.abs(t);ans=np.ones_like(t);ans[a>=1]=0
    j=(a>.5)&(a<1); x=2*a[j]-1
    ans[j]=expit(1/x-1/(1-x))
    return ans
NORM=2*quad(lambda x:(2*np.pi*x*float(response(x)))**2,0,1,points=[.5],epsabs=1e-12)[0]
def rates(target):
    # Favor smooth FFT lengths and a nonvanishing phase.
    alln=set()
    i=1
    while i<target*1.5+40:
        j=i
        while j<target*1.5+40:
            k=j
            while k<target*1.5+40:
                if k>=target*.67:alln.add(k)
                k*=5
            j*=3
        i*=2
    return min(alln,key=lambda n:float(abs(phase(n)-mp.mpf('.13')))+.004*abs(np.log(n/target)))
def work(L,K,Oscale=1.,power=.13):
    # K complete signal periods on either side of zero, [−K P,K P].
    # Repeating the centered state (not the bits) keeps the cyclic boundary
    # error bounded; K=3,5 (or 5,7) expose filter tails and finite tiling.
    N=P*L; periods=2*K; S=N*periods; duration=P*periods; Om=Oscale*N**power
    j=np.arange(N,dtype=np.int64);pi=np.longdouble(str(mp.pi)); om=pi/N
    s=j.astype(np.longdouble)
    c=np.sin(s*om)*np.cos((s+1)*om)/np.sin(om)
    local=np.remainder(np.longdouble('.5')*(j%2)+np.longdouble(str(eta))*(s-c),1)
    obs=np.empty(S,dtype=float); near=1
    for i,k in enumerate(range(-K,K)):
        z=np.longdouble(str(mp.frac(k*N*mu)))
        v=np.remainder(z+local,1)
        # Exact tie at n=0 under the prescribed initialization.
        if k==0:v[0]=0
        near=min(near,float(np.min(np.minimum(v,1-v)[(v!=0)])))
        obs[i*N:(i+1)*N]=v.astype(float)-.5
    state=rfft(obs,workers=2,overwrite_x=True)
    last=int(np.floor(Om*duration))
    freq=np.arange(last+1)/duration
    spec=state[:last+1]/S*(-np.expm1(-2j*np.pi*freq/L))*response(freq/Om)
    del state
    # Fixed I=[-1.25P,1.25P]; choose grid so endpoints exact; at least
    # 64 output samples per highest passed line in continuous time.
    tstep=int(np.ceil(64*Om*P/4))*4 # samples per waveform period P
    out=periods*tstep
    val=irfft(spec,n=out)*out
    it=np.arange((K*4-5)*tstep//4,(K*4+5)*tstep//4+1)
    dt=P/tstep
    energy=np.sum((val[it[:-1]]**2+val[it[1:]]**2)*(.5*dt))
    scaled=N**(2+2/d)*energy/Om**3
    fx=F(phase(L)); pred=P**4*NORM*2*fx**2
    return dict(lambda_rate=L,N=N,Omega=Om,phase=float(phase(L)),K_padded_periods=K,scaled_window_energy=scaled,predicted_profile=pred,ratio=scaled/pred,closest_nonzero_state_tie=near,time_grid_step=dt)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--quick',action='store_true');ap.add_argument('--max-rate',type=int,default=131072);args=ap.parse_args()
    lim=args.max_rate if not args.quick else 4096
    rows=[]
    for tar in [128,512,2048,8192,32768,131072,524288,2097152]:
        if tar>lim:break
        L=rates(tar)
        small=work(L,3);big=work(L,5)
        big['scaled_energy_pad3']=small['scaled_window_energy']
        big['relative_padding_difference']=abs(small['scaled_window_energy']/big['scaled_window_energy']-1)
        rows.append(big)
        if len(rows)==1:
            w=csv.DictWriter(sys.stdout,fieldnames=list(big));w.writeheader()
        w.writerow(big);sys.stdout.flush()
if __name__=='__main__':main()
