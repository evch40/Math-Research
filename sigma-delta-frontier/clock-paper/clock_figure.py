#!/usr/bin/env python3
"""Generate the two-panel analysis/experiment figure from the supplied CSV."""
import csv,sys
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from pathlib import Path
root=Path(__file__).resolve().parent
with (root/'incommensurate_check.csv').open() as f: rows=list(csv.DictReader(f))
fig,ax=plt.subplots(1,2,figsize=(8.15,2.72),layout='constrained')
t=np.linspace(1,45,550)
for p,color in [(2,'#285b96'),(4,'#ae4d24')]:
 d=p+1
 ax[0].plot(t,2+np.minimum(1,2*(t+d)/(d*t+1)),color=color,lw=1.9,label=f'contact order {p}')
ax[0].set(xlim=(1,45),ylim=(2.35,3.06),xlabel='critical-value type',ylabel='slow mean-square exponent',title='(a) Theoretical rate')
ax[0].legend(fontsize=8)
for case,name,col,mark in [('rational_min','rational minimum','#285b96','o'),('quadratic_min','quadratic irrational minimum','#ae4d24','s')]:
 a=[r for r in rows if r['bias']==case]
 rates=sorted({float(r['lambda']) for r in a})
 def m(lam,method,last):return float(next(r['mse'] for r in a if float(r['lambda'])==lam and r['method'].startswith(method) and r['setting'].startswith(last)))
 lag=np.array([m(l,'torus','64 units;') for l in rates])
 direct=np.array([m(l,'finite direct','1048576') for l in rates])
 spec=np.array([m(l,'bessel','512') for l in rates])
 ax[1].plot(rates,100*(direct/lag-1),marker=mark,color=col,lw=1.4,label=name)
 ax[1].plot(rates,100*(spec/lag-1),marker=mark,mfc='white',color=col,lw=1,linestyle=':')
ax[1].axhline(0,color='.55',lw=.6); ax[1].set_xscale('log',base=2)
ax[1].set(xlabel='sampling density',ylabel='difference from lag calculation (%)',title='(b) Finite numerical comparison')
ax[1].legend(fontsize=7);ax[1].set_xticks([14,28,55,111],labels=['14','28','55','111'])
for a in ax:a.grid(alpha=.18);a.tick_params(labelsize=8)
fig.savefig(root/'figures'/'clock-results.pdf',metadata={'CreationDate':None,'ModDate':None})

ax=plt.subplots(1,1,figsize=(6.3,2.65),layout='constrained')[1]
with (root/'clock_drift_check.csv').open() as f: drift=list(csv.DictReader(f))
for n,color,mark in [(16,'#285b96','o'),(32,'#ae4d24','s')]:
 d=[r for r in drift if int(r['N0'])==n and int(r['samples'])==(1<<19)]
 xx=np.array([float(r['integrated_drift_cells']) for r in d]);mean=float(d[0]['mean_all_registrations'])
 ax.plot(xx,[float(r['profile_reference'])/mean for r in d],color=color,lw=1.4,ls='-',label=f'{n} samples per nominal period')
 ax.plot(xx,[float(r['finite_mse'])/mean for r in d],marker=mark,color=color,ms=4,lw=0)
ax.axhline(1,ls='--',lw=.7,color='.55');ax.set(xlim=(-.05,3.12),xlabel='Integrated drift (sample cells)',ylabel='Error / full phase average')
ax.legend(fontsize=8);ax.grid(alpha=.15);ax.figure.savefig(root/'figures'/'clock-drift.pdf',metadata={'CreationDate':None,'ModDate':None})
