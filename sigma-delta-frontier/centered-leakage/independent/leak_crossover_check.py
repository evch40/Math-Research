"""Independent check: finite staircase rational-cycle power versus continuum leakage law.
Only a centered, first-order, raw signed DC reader; the test gain is flat to 1/2, zero beyond 3/4.
"""
from pathlib import Path
import math,csv
import numpy as np
from scipy.special import expit,roots_legendre,zeta
from scipy.optimize import minimize_scalar
out=Path(__file__).resolve().parent
def gain(v):
    v=np.abs(np.asarray(v,float)); g=(v<=.5).astype(float); m=(v>.5)&(v<.75);z=4*(v[m]-.5); g[m]=expit(1/z-1/(1-z)); return g
def limiting(s,n=320,cut=1024):
    # Piecewise quadrature prevents a nonanalytic join contaminating the passband.
    x,w=roots_legendre(n); nu=np.r_[.25*(x+1),.5+.125*(x+1)]; w=np.r_[w*.25,w*.125]; z2=(nu*gain(nu))**2
    if s==0:return 16*zeta(2)*np.dot(w,z2)
    k=np.arange(1,cut+1,dtype=float)[:,None];y=s*k/nu; f=np.exp(-y)*y**2/np.expm1(-y)**2
    return 2*s**3/3+16*zeta(2)/zeta(3)*np.dot(w,z2*(f/k**3).sum(axis=0))
def tors(n):
    P=np.arange(n+1); J=P*P
    for p in range(2,n+1):
        if P[p]==p: P[p::p]-=P[p::p]//p;J[p::p]-=J[p::p]//(p*p)
    return P,J
def finite(la,s,P,J,tail):
    ell=s/la; a=1-ell;lg=math.log1p(-ell);q=np.arange(1,1+math.ceil(tail/ell)); wgt=ell**2/a*np.exp(lg*q)/(-np.expm1(lg*q))
    dc=ell**4/(3*a*a)*np.sum(J[q]/q.astype(float)**2*np.log(-np.expm1(lg*q))**2)
    ac=0.
    for h in range(1,1+math.ceil(.75*q[-1]/la)):
        pos=(q>h*la/.75);v=q[pos]; t=v//np.gcd(v,h)
        ac+=np.sum(wgt[pos]*8*(np.sin(np.pi*h/v)*gain(la*h/v)/v)**2*(P[v]/P[t])*J[t]/3)
    return dc*la**3, ac*la**3
def brute(la,q,P,J):
    # Every coprime numerator p, entire *bit* cycle, every passed Fourier line.
    n=np.arange(q);f=np.fft.fftfreq(q); ga=gain(la*f);ga[0]=0; ac=0.
    for p in range(1,q):
        if math.gcd(p,q)!=1:continue
        bit=((n+1)*p)//q-(n*p)//q; coef=np.fft.fft(2*bit-1)/q
        ac+=np.dot(ga**2,abs(coef)**2)
    h=np.arange(1,1+int(.75*q/la));t=q//np.gcd(q,h)
    form=np.sum(8*(np.sin(np.pi*h/q)*gain(la*h/q)/q)**2*(P[q]/P[t])*J[t]/3)
    return ac,form
def main():
    opt=minimize_scalar(limiting,bounds=(.02,2),method='bounded',options={'xatol':1e-9})
    ref=limiting(0); S=[.125,opt.x,1.,1.5];L=[8,32,128,512];P,J=tors(math.ceil(40*max(L)/min(S))+2)
    print('optimum',opt.x,opt.fun,'ideal',ref,'gain',1-opt.fun/ref)
    with (out/'leak-crossover-check.csv').open('w',newline='') as fd:
        wr=csv.writer(fd);wr.writerow(['lambda','s','scaled_DC_40','scaled_AC_40','scaled_total','limiting_total','relative_gap','absolute_32_vs_40_tail_cutoff_gap'])
        for s in S:
            lim=limiting(s)
            for la in L:
                dc,ac=finite(la,s,P,J,40);tiny=abs(dc+ac-sum(finite(la,s,P,J,32)))
                wr.writerow([la,s,dc,ac,dc+ac,lim,(dc+ac)/lim-1,tiny])
                print('l,s',la,s,'scaled',dc+ac,'limit',lim,'gapfrac',(dc+ac)/lim-1)
    with (out/'leak-orbit-check.csv').open('w',newline='') as fd:
        wr=csv.writer(fd);wr.writerow(['lambda','period','coprime_numerators','direct_FFT_summed_AC','arithmetic_summed_AC'])
        for q in [29,64,81,120,189,231]:
            for la in [8,16,24]:wr.writerow([la,q,P[q],*brute(la,q,P,J)])
if __name__=='__main__':main()
