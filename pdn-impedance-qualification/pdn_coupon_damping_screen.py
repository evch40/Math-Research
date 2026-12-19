"""Offline model sensitivity with optional common loss before the 3-cap bank.

This screen is numerical, not an all-tolerances certificate. See associated
benchmark notes for the MIT upstream geometry and model versus simulation limits.
"""
import argparse, itertools, json, math, pathlib, subprocess, tempfile
import numpy as np
from scipy.optimize import differential_evolution,minimize_scalar
BAND=(1e5,3e7)
C=np.array([1e-7,1e-6,1e-6,1e-6])
R=np.array([3e-2,1.2e-2,1.2e-2,1.2e-2])
L=np.array([.68e-9,.85e-9,.85e-9,.85e-9])
CPP=1.195315355295e-10
L1=1.3133657384023087e-10
L2=1.8507991364394658e-10
F=np.geomspace(*BAND,40001)
LOG_F=np.log10(F)
def imp(f,cf,rf,rd):
    s=2j*math.pi*np.atleast_1d(f)
    y=np.tile(s,(4,1)).T
    a=1/(R*np.array(rf)+y*L+1/(y*C*np.array(cf)))
    return 1/(s*CPP + 1/(.01+s*2e-9) + 1/(rd+s*L1+1/a[:,1:].sum(axis=1)) +
              1/(s*L2+1/a[:,0]))
def peak(cf,rf,rd):
    vals=abs(imp(F,cf,rf,rd))
    extrema=np.where((vals[1:-1]>=vals[:-2])&(vals[1:-1]>=vals[2:]))[0]+1
    opts=[(vals[0], F[0]), (vals[-1],F[-1])]
    for j in extrema:
        g=minimize_scalar(lambda v:-abs(imp(10**v,cf,rf,rd)[0]),
                          bounds=(LOG_F[j-1],LOG_F[j+1]),method="bounded",
                          options={"xatol":1e-14})
        opts.append((-g.fun,10**g.x))
    return tuple(map(float,max(opts)))
def run_spice(ng,root,label,cf,rf,rd):
    cap=[];extra=["RDS ic rd "+str(rd),"LSS rd csite1 "+str(L1)] if rd else ["LSS ic csite1 "+str(L1)]
    for i in range(4):
        cap += [f"RE{i} csite{2 if i==0 else 1} a{i} {R[i]*rf[i]:.17g}",
                f"LE{i} a{i} b{i} {L[i]:.17g}",f"CE{i} b{i} 0 {C[i]*cf[i]:.17g}"]
    deck="\n".join(["Coupon comparison","IAC 0 ic DC 0 AC 1","RVR ic vr .01","LVR vr 0 2n",
         "CPP ic 0 "+str(CPP),"LS2 ic csite2 "+str(L2)]+extra+cap+[
         ".control","set wr_singlescale","set wr_vecnames","set numdgt=15","ac dec 2000 100k 30meg",
         "wrdata "+label+".dat vr(ic) vi(ic)","quit",".endc",".end",""])
    (root/(label+".cir")).write_text(deck)
    subprocess.run([ng,"-b",label+".cir"],cwd=root,capture_output=True,text=True,check=True)
    f,re,im=np.loadtxt(root/(label+".dat"),skiprows=1).T
    zs=re+1j*im; z=imp(f,cf,rf,rd)
    err=float(np.max(np.abs(z-zs)))
    assert err<1e-12
    # Include both band endpoints exactly, even if DEC sweep omitted upper.
    end=abs(imp(BAND,cf,rf,rd))
    pv,fp=peak(cf,rf,rd)
    j=int(np.argmax(abs(zs)))
    return dict(C_factors=cf,ESR_factors=rf,common_damping_ohm=rd,refined_peak_mohm=pv*1000,
                refined_peak_frequency_hz=fp,spice_grid_peak_mohm=float(abs(zs[j]))*1000,
                spice_grid_peak_frequency_hz=float(f[j]),band_endpoint_mohm=[float(x*1000) for x in end],
                points=len(f),max_spice_complex_disagreement_ohm=err)
def interior_search(rd_box):
    candidates=[]
    for flo,fhi in [(1e5,4e6),(4e6,20e6),(20e6,30e6)]:
        bounds=[(np.log10(flo),np.log10(fhi))]+[(.9,1.1)]*4+[(.8,1.)]*4+[rd_box]
        for seed in (123,3666):
            def obj(x):
                return -float(abs(imp(10**x[0],x[1:5],x[5:9],x[9])[0]))
            sol=differential_evolution(obj,bounds,seed=seed,popsize=10,maxiter=600,tol=5e-10,polish=True)
            candidates.append((float(-sol.fun),float(10**sol.x[0]),sol.x.tolist()))
    return sorted(candidates, key=lambda q:q[0],reverse=True)[0]
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ngspice",default="ngspice")
    a=p.parse_args()
    ng=str(pathlib.Path(a.ngspice).resolve()) if "/" in a.ngspice else a.ngspice
    with tempfile.TemporaryDirectory(prefix="pdn-damping-") as path:
        root=pathlib.Path(path)
        sc={
            "detuned_undamped":([.9]*4,[.8]*4,0.),
            "damped_low_resonance_same_case":([.9]*4,[.8]*4,.010),
            "damped_high_resonance_corner":([.9,1.1,1.1,1.1],[.8]*4,.010),
            "damped_30mhz_corner":([1.1]*4,[1]*4,.010),
            "damped_high_resonance_corner_rd_low":([.9,1.1,1.1,1.1],[.8]*4,.009),
        }
        o={k:run_spice(ng,root,k,*args) for k,args in sc.items()}
        for label,box in [("fixed_10mohm",(.010,.010)),("damping_9_to_11mohm",(.009,.011))]:
            val,f,q=interior_search(box)
            o[label]={"numeric_joint_best_found_mohm":val*1000,"at_hz":f,
                      "validated_point":run_spice(ng,root,label,q[1:5],q[5:9],q[9])}
        print(json.dumps(o,indent=2))
if __name__=="__main__":main()
