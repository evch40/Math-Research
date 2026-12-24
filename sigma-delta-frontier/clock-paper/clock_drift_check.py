#!/usr/bin/env python3
"""Finite observation vs clock detuning, same physical sine at all runs.
Positive-time readout, actual timestamps, opaque true long-time reference
independently approximated by harmonics and a phase grid. No exponent fit.
"""
import csv,sys
import numpy as np
from incommensurate_check import gain
A=np.sqrt(2)/16;MU=.5+A;P=2.;START=.173;Z=7/19
def phase_curve(N,nphase=512,mcut=1024):
    phase=(np.arange(nphase)+.5)/nphase
    j=np.arange(N)
    v=(A/(2*np.sin(np.pi/N)))*np.sin((2*np.pi/N)*(j[None,:]+phase[:,None]+.5))
    energy=np.zeros(nphase)
    for m in range(1,mcut+1):
        ma=N*m*MU;q0=int(np.floor(ma));ks=np.arange(-2,3);kk=ma-q0+ks
        weight=8/(np.pi*m)**2*(np.sin(np.pi*kk/N)*gain(kk/P))**2
        arr=np.fft.fft(np.exp((2j*np.pi*m)*v),axis=1)/N
        energy+=np.abs(arr[:,(ks-q0)%N])**2@weight
    return phase,energy
def direct(N,m,d):
    # This choice gives exactly m N (1/R-1/N)=d in real arithmetic.
    R=N/(1+d/m);lam=R/P;g=int(np.ceil(80*lam))
    j=np.arange(-g-1,m+g,dtype=np.longdouble); pi=np.arccos(np.longdouble(-1))
    w=2*pi/R;phi=2*pi*START/N
    # Subtract the value at the origin to implement the prescribed reset.
    s=MU*j+A*(np.sin(w*(j+.5)+phi)-np.sin(w*.5+phi))/(2*np.sin(w/2))
    bits=np.diff(np.floor(Z+s));x=MU+A*np.cos(w*j[1:]+phi)
    f=np.fft.rfftfreq(len(x))*float(lam)
    reconstructed=np.fft.irfft(np.fft.rfft(np.asarray(2*(x-bits),dtype=float))*gain(f),n=len(x))
    return float(R),float(np.mean(reconstructed[g:g+m]**2))
def run():
    w=csv.writer(sys.stdout);w.writerow(['N0','samples','integrated_drift_cells','R','finite_mse','profile_reference','mean_all_registrations','relative_error'])
    for N in (16,32):
        grid,en=phase_curve(N);q=(np.arange(1<<14)+.5)/(1<<14)
        for d in (0,.25,.5,1,3):
            expected=np.mean(np.interp(START+d*q,grid,en,period=1.))
            for m in (1<<15,1<<17,1<<19):
                R,v=direct(N,m,d);w.writerow((N,m,d,R,v,expected,np.mean(en),v/expected-1));sys.stdout.flush()
if __name__=='__main__':run()

