"""Numerical replay of a published synthetic PDN coupon's reduced passive circuit.

Source: https://github.com/markomij12/PDN-CoSimulation/tree/497c349ce1c4d89a4fbc4f5329fc9539f5625670 (MIT)
Python + NumPy + SciPy + local ngspice. Run: python pdn_coupon_screen.py --ngspice /path/to/ngspice
No network, hardware access, or S-parameter extraction. Scenario factors other than
nominal are modeled stress cases, not vendor tolerance or field data.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
from math import pi,hypot,log
import numpy as np
from scipy.optimize import minimize_scalar

BAND=(1e5,3e7)
TARGET=0.05
L1=0.04e-9*log(4.0/0.15)
L2=0.04e-9*log(hypot(15.2,2.0)/0.15)
CPP=8.854187817e-12*4.5*30e-3*20e-3/(.2e-3)
C=np.array([.1e-6, 1e-6, 1e-6, 1e-6])
RP=np.array([.030, .012, .012, .012])
LP=np.array([.68e-9, .85e-9, .85e-9, .85e-9])
p0=np.ones(10)
def z(f,p=p0):
    s=np.atleast_1d(f)[...,None]*(2j*pi)
    c=p[:4]*C
    r=p[[4,5,5,5]]*RP
    l=p[[6,7,7,7]]*LP
    y=1/(r+s*l+1/(s*c))
    sd=s[...,0]
    return 1/(sd*CPP+1/(1e-2*p[8]+sd*2e-9*p[9])+1/(sd*L1+1/y[...,1:].sum(axis=-1))+1/(sd*L2+1/y[...,0]))

fs=np.geomspace(*BAND,40001)
lf=np.log10(fs)
def peak(p):
    a=np.abs(z(fs,p)); ids=np.where((a[:-2]<=a[1:-1]) & (a[2:]<=a[1:-1]))[0]+1
    results=[(a[0],float(fs[0])),(a[-1],float(fs[-1]))]
    for i in ids:
        ans=minimize_scalar(lambda t:-abs(z(10**t,p)[0]),bounds=(lf[i-1],lf[i+1]),method='bounded',options={'xatol':1.e-14})
        results.append((-ans.fun,10**ans.x))
    return max(results)
def case(p):
    return [f"RVR ic nvr {0.01*p[8]:.17g}",f"LVR nvr 0 {2e-9*p[9]:.17g}",f"CPP ic 0 {CPP:.17g}",
            f"LS1 ic csite1 {L1:.17g}",f"LS2 ic csite2 {L2:.17g}"]+[
        line for j in range(4) for line in [
            f"RE{j} csite{2 if j==0 else 1} c{j}a {RP[j]*p[4 if j==0 else 5]:.17g}",
            f"LE{j} c{j}a c{j}b {LP[j]*p[6 if j==0 else 7]:.17g}",
            f"CE{j} c{j}b 0 {C[j]*p[j]:.17g}",
        ]]
def deck(p, p_dec=2000, out="result.dat"):
    return "\n".join(["Coupon driving-point impedance","IAC 0 ic DC 0 AC 1"]+case(p)+[
        ".control","set wr_singlescale","set wr_vecnames","set numdgt=15",f"ac dec {p_dec} 100k 30meg",
        f"wrdata {out} vr(ic) vi(ic)","quit",".endc",".end",""])

def run(ng,workdir):
    grid=np.geomspace(1e5,1e9,81)
    ix=(grid>=BAND[0])&(grid<=BAND[1])
    sc={
        "nominal":p0.copy(),
        "C_-10pct_only":np.array([.9]*4+[1.]*6),
        "ESR_-20pct_only":np.array([1.]*4+[.8]*2+[1.]*4),
        "C_-10pct_ESR_-20pct":np.array([.9]*4+[.8]*2+[1.]*4),
        "C_0.765_illustrative_temperature":np.array([.765]*4+[1.]*6),
        "C_-10pct_ESR_-20pct_Lvrm_+20pct":np.array([.9]*4+[.8]*2+[1.]*3+[1.2]),
    }
    out={}
    for name,p in sc.items():
        q=workdir/(name+".cir");q.write_text(deck(p,2000,name+".dat"))
        subprocess.run([ng,"-b",q.name],cwd=workdir,text=True,capture_output=True,check=True)
        observed=np.loadtxt(workdir/(name+".dat"),skiprows=1)
        fr,re,im=observed.T
        ngz=re+1j*im
        exact=z(fr,p)
        diff=max(np.abs(ngz-exact))
        assert diff<3e-9, diff
        v,fp=peak(p)
        vals=np.abs(ngz);k=vals.argmax()
        original_values=np.abs(z(grid,p))
        g=int(np.argmax(np.where(ix,original_values,0.)))
        out[name]={"scenario_factor_ordered":[float(f) for f in p.tolist()],
          "numerical_refined_peak_mohm":1000*float(v),"frequency_at_peak_hz":float(fp),
          "upstream_default_grid_peak_mohm":1000*float(original_values[g]),"upstream_grid_peak_frequency_hz":float(grid[g]),
          "ngspice_grid_peak_mohm":1000*float(vals[k]),"ngspice_grid_peak_frequency_hz":float(fr[k]),
          "ngspice_samples":len(fr),"max_ngspice_complex_disagreement_ohm":float(diff)}

    crossing=out["C_-10pct_ESR_-20pct"]
    assert crossing["upstream_default_grid_peak_mohm"] < 50 < crossing["ngspice_grid_peak_mohm"]
    return out

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ngspice",default="ngspice")
    a=p.parse_args()
    ng_spice=str(Path(a.ngspice).resolve()) if "/" in a.ngspice else a.ngspice
    with tempfile.TemporaryDirectory(prefix="pdn-coupon-screen-") as d:
        print(json.dumps(run(ng_spice,Path(d)),indent=2,sort_keys=True))
