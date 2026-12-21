"""Nonbiological Fig. 2e optical calibration witness; no detector-noise input.
Usage: python continuous_certificate.py F6.xlsb
Accepts the authors' unmodified source XLSB for Fig. 2.
Source DOI 10.17863/CAM.126013; publisher MOESM6 XLSB SHA256
c4eefe300943b148c2ce1691a25728a0628da8e1c10c6d2d89a41988a17aba9c.
"""
from argparse import ArgumentParser
import numpy as np
from pathlib import Path
from verify_calibration import measured_transmission

def data(path):
    a = measured_transmission(Path(path))
    assert np.min(a[:,1:]) >= 0
    return a

def continuous_map(a, lo, hi, K):
    # Integrate each calibrated, piecewise-linear optical transmission trace
    # exactly against cos/sin modes of the interval. No signal pixelization.
    x = np.r_[0., (a[(a[:,0] > lo) & (a[:,0] < hi),0]-lo)/(hi-lo), 1.]
    y = np.stack([np.interp(lo+(hi-lo)*x, a[:,0], a[:,j]) for j in range(1,201)])
    d = np.diff(x)
    m = (x[:-1]+x[1:])/2
    h = d/2
    mid = (y[:,:-1]+y[:,1:])/2
    slope = np.diff(y, axis=1)/d
    om = 2*np.pi*np.arange(1,K+1)
    ang = h[:,None]*om
    zeroth = np.sinc(ang/np.pi)*d[:,None]
    first = 2j*h[:,None]**2*(ang*np.cos(ang)-np.sin(ang))/ang**2
    osc = np.exp(-1j*m[:,None]*om)
    coeff = (mid@(zeroth*osc) + slope@(first*osc))
    M = np.sqrt(2)*np.column_stack((coeff.real,-coeff.imag))
    return mid@d, M

def positive_pair(v):
    K = v.shape[0]//2
    theta = 2*np.pi*np.arange(20001)/20001
    k = np.arange(1,K+1)
    a,b = v[:K],v[K:]
    vt = np.sqrt(2)*(np.cos(theta[:,None]*k)@a + np.sin(theta[:,None]*k)@b)
    lip = 2*np.pi*np.sqrt(2)*np.sum(k*np.hypot(a,b))
    bound = np.max(np.abs(vt)) + lip/(2*len(vt))
    return v/bound

def witness(M, dc):
    _,sv,W = np.linalg.svd(M,full_matrices=False)
    V = positive_pair(W[-1])
    y = M@V
    # Optical calibration measurement units only. Unit-input RMS exact by basis.
    print(f"cond {sv[0]/sv[-1]:.9g} weak1pct {np.sum(sv<.01*sv[0])} "
          f"gain min/max {sv[-1]/np.sqrt(len(dc)):.9g} {sv[0]/np.sqrt(len(dc)):.9g}")
    print(f"half-pair input RMS {np.linalg.norm(V):.9g}; "
          f"optical response RMS {np.sqrt(np.mean(y*y)):.9g} peak {np.max(np.abs(y)):.9g}; "
          f"relative to mean DC {np.sqrt(np.mean(y*y))/np.mean(dc):.9g} "
          f"{np.max(np.abs(y))/np.mean(dc):.9g}")
    print(f"equivalent read-noise spread {sv[0]**2/sv[-1]**2:.9g}; "
          f"best-phase conservative strong-to-weak sensitivity ratio "
          f"{sv[0]/np.sqrt(len(dc))/np.max(np.abs(M@W[-1])):.9g}")
    return V

def holdout(a):
    _, train = continuous_map(a[::2],6250,6670,78)
    d, test = continuous_map(a[1::2],6250,6670,78)
    idx=np.arange(200)
    for block in (idx%5, idx//40):
        name="interleaved" if block[0] != block[1] else "contiguous"
        for fold in range(5):
            keep=block==fold
            _,_,W=np.linalg.svd(train[~keep],full_matrices=False)
            v=positive_pair(W[-1])
            z=test[keep]@v/d[keep].mean()
            print(name,fold,"input rms",np.linalg.norm(v),
                  "output rms",np.sqrt(np.mean(z*z)),"output max",max(abs(z)))

if __name__ == "__main__":
    ap=ArgumentParser()
    ap.add_argument("source")
    args=ap.parse_args()
    a=data(args.source)
    for lo,hi in [(6250,6670),(6246.096,6246.096+420)]:
        print("Continuous Fourier basis, interval", lo,hi)
        for k in [20,40,60,78]:
            r,M = continuous_map(a,lo,hi,k)
            print("Cutoff", k)
            witness(M,r)
    holdout(a)
