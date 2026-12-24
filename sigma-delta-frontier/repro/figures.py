#!/usr/bin/env python3
"""Rebuild the two manuscript figures and machine-readable digest inventory."""
from pathlib import Path
import csv,math,hashlib
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
root=Path(__file__).resolve().parent
results=root/'results';fig=root/'figures';fig.mkdir(exist_ok=True)
mpl.rcParams.update({'font.size':8,'axes.spines.top':False,'axes.spines.right':False,
  'legend.frameon':False,'axes.labelsize':8,'pdf.fonttype':42,'svg.fonttype':'none',
  'axes.prop_cycle':mpl.cycler(color=['#196676','#b85624','#484868','#987a20'])})
COL=['#196676','#b85624','#484868','#987a20']
def read(name):return list(csv.DictReader((results/name).open()))
def sel(a,**kw):return [x for x in a if all(x[k]==str(v) for k,v in kw.items())]
def vals(a,k):return np.array([float(x[k]) for x in a])
def finalize(f,name):
    f.tight_layout(w_pad=2)
    f.savefig(fig/(name+'.pdf'),bbox_inches='tight',metadata={'CreationDate':None,'ModDate':None})
    f.savefig(fig/(name+'.png'),bbox_inches='tight',dpi=190)
d=read('direct.csv');fdata=read('finite.csv');lag=read('lag.csv')
f,ax=plt.subplots(1,2,figsize=(7.1,2.75))
a,b=ax
for j,(c,lab) in enumerate([('biased','Original bias'),('offset','Bias shifted')]):
 v=sel(d,case=c,stop='0.75');line=sel(lag,case=c,cutoff_phys=64,fft_period=512)
 a.loglog(vals(v,'L'),vals(v,'mse'),'.-',color=COL[j],label=lab,ms=4)
 a.loglog(vals(line,'L'),vals(line,'mse'),'o',mfc='none',ms=6,color=COL[j])
a.set(xlabel='Sample rate $\\lambda$',ylabel='Reconstruction MSE',title='(a) One fixed tone, two DC levels')
a.legend(fontsize=7)
for j,(c,lab) in enumerate([('biased','Original'),('near','Near rational')]):
 v=sel(fdata,case=c,g=8,density=8)
 k=np.array([4,16,64,256]);e=np.array([vals(sel(v,K=int(t)),'mse') for t in k])*1e6
 b.fill_between(k,np.min(e,axis=1),np.max(e,axis=1),color=COL[j],alpha=.20)
 b.plot(k,np.median(e,axis=1),'.-',label=lab,color=COL[j])
b.set_xscale('log',base=2);b.set_xticks(k,labels=k)
b.set(xlabel='Core duration (input periods)',ylabel=r'MSE $\times 10^6$',title='(b) Three initial phases, $\\lambda=79$')
b.legend(fontsize=7);finalize(f,'finite_records')
f,(a,b)=plt.subplots(1,2,figsize=(7.1,2.75))
r=read('iid_spectrum.csv')
for j,w in enumerate([1/64,1/32,1/16,1/4]):
 st=sel(r,width=w,M=256,mode='static');fr=sel(r,width=w,M=256,mode='fresh')
 a.semilogx(vals(st,'L'),vals(fr,'total_mse')/vals(st,'total_mse'),'.-',color=COL[j],ms=4,label=f'$w=1/{int(1/w)}$')
a.axhline(1,color='#888888',lw=.6);a.set(xlabel='Sample rate $\\lambda$',ylabel='Fresh / static MSE',title='(a) Near-half DC, uniform laws');a.legend(fontsize=7,ncol=2)
r=read('matched.csv');pos=np.arange(3);dx=.24
for j,(m,lab) in enumerate([('none','No offset'),('static','Static'),('dynamic','Fresh')]):
 vs=[vals(sel(r,case=c,mode=m,L=635),'mse')*1e9 for c in ['biased','r2','multitone']]
 mean=np.array([x.mean() for x in vs]);se=np.array([x.std(ddof=1)/math.sqrt(len(x)) for x in vs])
 b.bar(pos+dx*(j-1),mean,width=dx*.90,color=COL[j],label=lab)
 b.errorbar(pos+dx*(j-1),mean,yerr=se,fmt='none',color='#222222',capsize=2,lw=.65)
b.set_yscale('log');b.set_xticks(pos,['Biased tone','Flat extremum','Multitone'],fontsize=7)
b.set(title='(b) Equal code swing, $\\lambda=635$',ylabel=r'MSE $\times 10^9$');b.legend(fontsize=6,ncol=2)
finalize(f,'static_vs_fresh')
files=sorted(results.glob('*.csv'))
(results/'sha256.tsv').write_text('sha256\\tname\\n'.replace('\\t','\t').replace('\\n','\n')+''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'\t'+p.name+'\n' for p in files))
