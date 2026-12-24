"""Plot finite-clock versus action-law diagnostics, not an extreme-tail fit."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import rcParams
rcParams.update({'font.size':9,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
root=Path(__file__).resolve().parent
with (root/'clock-law-moderate.csv').open() as f: rows=[{k:float(v) for k,v in x.items()} for x in csv.DictReader(f) if int(x['M'])==12]
fig,(ax,bx)=plt.subplots(1,2,figsize=(8.1,3.05),constrained_layout=True)
prob=np.array([.1,.5,.9,.99]); colors=['#206190','#ad521a','#357956']; xs=[0,.25,.5]
for j,xi in enumerate(xs):
 group=[r for r in rows if r['trigger']==xi]
 y=np.array([[r['clock_CDF_at_Haar_q'+str(q)] for q in [10,50,90,99]] for r in group])-prob
 xx=np.arange(4)+(j-1)*.17
 ax.vlines(xx,y.min(axis=0),y.max(axis=0),color=colors[j],lw=1.1)
 ax.scatter(xx,y.mean(axis=0),s=20,marker=['o','s','^'][j],label=str(xi),color=colors[j])
 for dx,key,cc,mark in [(-.10,'Wasserstein_1_clock_vs_Haar','#206190','o'),(.10,'W1_vs_incorrect_independent_per_m_h','#ad521a','s')]:
  yy=np.array([r[key] for r in group]); x=xi*4+dx
  bx.vlines(x,yy.min(),yy.max(),color=cc,lw=2)
  bx.scatter(x,yy.mean(),s=25,color=cc,marker=mark,label=({'o':'Shared level','s':'Split level'}[mark] if not j else None))
ax.axhline(0,color='0.5',lw=.7);ax.set_xticks(range(4),['10th','50th','90th','99th']);ax.set_ylabel('Clock CDF minus nominal probability');ax.set_xlabel('Quantile of the action model');ax.set_title('(a) Moderate probabilities, $M=12$');ax.legend(title='Trigger',ncol=3,fontsize=7,title_fontsize=7,frameon=False,loc='best',handletextpad=.1,columnspacing=.7)
bx.set_xticks([0,1,2],['0','1/4','1/2']);bx.set_xlabel('Fractional-sample trigger');bx.set_ylabel('1-Wasserstein distance (cubic units)');bx.set_title('(b) Effect of splitting shared levels');bx.legend(frameon=False,fontsize=8);bx.set_ylim(bottom=0)
for a in [ax,bx]:a.grid(axis='y',alpha=.18,linewidth=.5)
(root/'figures').mkdir(exist_ok=True);fig.savefig(root/'figures/moderate-law.pdf',metadata={'Creator':'clock_law_figure.py','CreationDate':None,'ModDate':None});plt.close(fig)
