#!/usr/bin/env python3
"""Independent reproducibility tests. Baseline direct.csv used ONLY after own outputs computed.
Usage: python independent_checks.py --out result.csv --reference ../sigma_compute/results/direct.csv
No network. Results are numerical simulations, not physical measurements or formal proofs."""
import argparse,csv,hashlib,platform,json
from pathlib import Path
import numpy as np
import mpmath as mp
mp.mp.dps=90
R=mp.sqrt(2)
Q=2**192; ROOT=mp.mpf(1)/2
def xshape(cs,case):
    if case=='biased': return ROOT+(R/16)*(1-cs)
    if case=='offset': return ROOT+(R/16)*(1-cs)+R/128
    if case=='unbiased': return ROOT+R*cs/16
    if case=='r2': return ROOT+R*(1-cs)**2/32
    if case=='r3': return ROOT+R*(1-cs)**3/64
    if case=='rational': return ROOT+(1-cs)/16
    if case=='near': return ROOT+(mp.mpf(1)/16+R/(2**36))*(1-cs)
    if case=='multitone': return ROOT+R*cs/16+(2*cs*cs-1)/25
    raise ValueError(case)
def make_wave(n,case,costab):
    u=[int(mp.nint(xshape(cs,case)*Q)) for cs in costab]
    pref=np.array([0]+list(np.cumsum(np.array(u,dtype=object))),dtype=object)
    return u,pref
def closed_bits(us,pref,blocks):
    # Compare adjacent integer parts of the cumulative input, NOT feedback iteration.
    z=(7*2**112//19)*2**80
    block=pref[-1]; last=z//Q; out=np.empty(blocks*len(us),dtype=np.int8)
    for k in range(blocks):
        starts=(z+k*block+pref)//Q
        out[k*len(us):(k+1)*len(us)] =2*np.asarray(starts[1:]-starts[:-1],dtype=np.int8)-1
    return out
def eval_mses(err,L,K,G,stop):
    T=8*(K+2*G)
    freqs=np.fft.fftfreq(len(err),d=1/L)
    af=np.abs(freqs); w=np.zeros(len(af)); w[af<=.5]=1.
    transition=(af>.5)&(af<stop)
    u=(af[transition]-.5)/(stop-.5)
    with np.errstate(over='ignore'):
        w[transition]=1/(1+np.exp(1/(1-u)-1/u))
    ids=np.flatnonzero(w>0)
    cs=np.fft.fft(err)[ids]/len(err)*w[ids]
    ks=np.rint(freqs[ids]*T).astype(int)
    synthlen=T*4
    spec=np.zeros(synthlen,complex)
    spec[ks%synthlen]=cs
    trace=(np.fft.ifft(spec)*synthlen).real
    sampled=float(np.mean(trace[32*G:32*(G+K)]**2))
    # Exact continuous-time integral of THIS guarded, periodically extended bit record.
    sq=np.fft.fft(trace**2)/synthlen
    ns=np.rint(np.fft.fftfreq(synthlen)*synthlen).astype(int)
    # Squaring introduces at most frequency 2*stop; stop=1 at open edge, 2*stop<=2 Nyquist.
    frac=8*K/T
    integral=float((sq @ (np.sinc(ns*frac)*np.exp(2j*np.pi*ns*(8*G/T+frac/2)))).real)
    return sampled,integral
def run():
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--reference',type=Path);args=ap.parse_args()
    compare={}
    if args.reference:
        for r in csv.DictReader(args.reference.open()):compare[r['case'],int(r['L']),float(r['stop'])]=r
    cases=['biased','offset','unbiased','r2','r3','rational','near','multitone']
    Ls=(12,19,27,39,56,79,113,161,229,327,461,653,929)
    rows=[]
    for L in Ls:
        n=L*8; K=96 if L<=461 else 48; G=4
        cs=[mp.cospi(2*mp.mpf(i)/n) for i in range(1,n+1)]
        for case in cases:
            raw,pref=make_wave(n,case,cs); bits=closed_bits(raw,pref,K+2*G)
            digest=hashlib.sha256(bits.tobytes()).hexdigest()
            err=np.tile([2*(x/Q)-1 for x in raw],K+2*G)-bits
            for stop in (.75,1):
                s,i=eval_mses(err,L,K,G,stop)
                ref=compare.get((case,L,stop))
                rows.append(dict(case=case,L=L,K=K,guard=G,stop=stop,digest=digest,
                      reproduced_digest=(digest==ref['digest']) if ref else '',
                      sampled_mse=s,analytically_integrated_record_mse=i,
                      relative_core_quadrature_bias=(s-i)/i,
                      abs_relative_repro_error=abs(s-float(ref['mse']))/float(ref['mse']) if ref else ''))
    with args.out.open('w',newline='') as fp:
        writer=csv.DictWriter(fp,fieldnames=list(rows[0]));writer.writeheader();writer.writerows(rows)
    print(json.dumps(dict(python=platform.python_version(),numpy=np.__version__,mpmath=mp.__version__,
                rows=len(rows),bit_digest_matches=sum(r['reproduced_digest'] is True for r in rows),
                max_rel_repro=max((r['abs_relative_repro_error'] for r in rows),default=None),
                max_rel_quadrature=max(abs(r['relative_core_quadrature_bias']) for r in rows)),indent=2))
if __name__=='__main__':run()

