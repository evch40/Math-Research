"""One fixed sample count, three sampling phases, two state-Fourier phases; no fitted slope.
Purely synthetic. Direct cumulative-sum coefficient and Bessel expansion are computed separately.
"""
import csv, sys
import numpy as np
from scipy.special import jv
m,r,n,N=16,2,8,4096
delta,eps=1/N,1/(m*N*N)
mu,A=(n+eps)/m,(r+delta)/m
i=np.arange(N); ell=np.arange(-12,13)
Z=np.pi*(r+delta)/np.sin(np.pi/N)
writer=csv.writer(sys.stdout)
writer.writerow(("N","m","phase_factor","reset","k","direct_abs","bessel_abs","abs_diff","turn_pair_abs"))
for phase_factor in (0., .25, .5):
    phase=phase_factor*np.pi/(r*N)
    x=mu+A*np.cos(2*np.pi*i/N+phase)
    S=np.concatenate(([0.],np.cumsum(x[1:],dtype=np.longdouble)))
    for z in (0.,.123):
        for k in (0,1,2):
            u=np.remainder(m*(S+z)-n*i-(N*eps+k)*i/N,1.)
            direct=abs(np.mean(np.exp(2j*np.pi*np.asarray(u,dtype=np.float64))))
            vals=np.where(ell%2,-1.,1.)*np.exp(1j*ell*N*phase)*jv(k+ell*N,Z)
            bes=abs(np.sum(vals)); pair=abs(np.sum(vals[abs(ell)==r]))
            writer.writerow([N,m,phase_factor,z,k,'%.12g'%direct,'%.12g'%bes,'%.3g'%abs(direct-bes),'%.12g'%pair])
