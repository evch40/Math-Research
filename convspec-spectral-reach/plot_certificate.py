"""Produce original black-and-white plot from the optical calibration."""
from argparse import ArgumentParser
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from continuous_certificate import data, continuous_map, witness

p=ArgumentParser()
p.add_argument("source")
args=p.parse_args()
a=data(args.source)
r,M=continuous_map(a,6250,6670,78)
v=witness(M,r)

plt.rcParams.update({"font.family":"serif","font.size":9,"axes.spines.top":False,
                     "axes.spines.right":False,"pdf.fonttype":42,"axes.linewidth":.7})
fig=plt.figure(figsize=(6.30,4.90),layout="constrained")
g=fig.add_gridspec(2,2)
a0=fig.add_subplot(g[:,0])
for k,linestyle in [(40,"--"),(60,":"),(78,"-")]:
    _,m=continuous_map(a,6250,6670,k)
    sv=np.linalg.svd(m,compute_uv=False)/np.sqrt(200)
    a0.semilogy(np.arange(1,2*k+1),sv,label=f"Modes 1–{k}",ls=linestyle,c="k",lw=1.05)
a0.set(xlabel="Ordered singular direction",ylabel="RMS optical gain",
       title="a   Measured transfer")
a0.legend(loc="upper right",frameon=False)
a0.grid(axis="y",alpha=.20)

a1=fig.add_subplot(g[0,1])
x=np.linspace(0,1,1800)
k=np.arange(1,79)
vcur=np.sqrt(2)*(np.cos(2*np.pi*x[:,None]*k)@v[:78]+np.sin(2*np.pi*x[:,None]*k)@v[78:])
a1.plot(6250+420*x,1+vcur,c="k",lw=.65,label="$1+v$")
a1.plot(6250+420*x,1-vcur,c="0.45",ls="--",lw=.65,label="$1-v$")
a1.set(xlabel=r"Wavenumber (cm$^{-1}$)",ylabel="Normalized input",
       title="b   Equal-power pair")
a1.legend(frameon=False,ncols=2,loc="upper right",fontsize=8)

a2=fig.add_subplot(g[1,1])
a2.plot(np.arange(1,201),1e6*(M@v)/r.mean(),c="k",lw=.9)
a2.axhline(0,c="0.55",lw=.55)
a2.set(xlabel="Measured phase setting",ylabel="Half-contrast (ppm of DC)",
       title="c   Predicted optical difference")
fig.savefig(Path(__file__).with_name("calibration.pdf"),metadata={"CreationDate":None})
