"""Generate crossings.pdf from the closed-form roots. Run in real-zeros-prl."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams.update({'pdf.fonttype':42,'font.size':8.5,'axes.linewidth':.6,
                     'mathtext.fontset':'stix','font.family':'DejaVu Sans'})
L=2.
A=L-1/(4*L)
D=A*A-L*L
def roots(t):
    z=np.exp(1j*t)
    b=L*np.sqrt(1+z**(-2)/(2*L**2))
    return z*(A+b),z*(A-b)
t=np.linspace(0,2*np.pi,2401)
angle=np.arccos(A/(4*L*D))
extra=np.sort([angle,np.pi-angle,np.pi+angle,2*np.pi-angle])
assert max(abs(roots(extra)[1].imag)) < 1e-13
fig,axes=plt.subplots(2,1,figsize=(3.38,2.46),sharex=True)
fig.subplots_adjust(left=.195,right=.976,bottom=.185,top=.97,hspace=.20)
for j,(ax,y,color) in enumerate(zip(axes,roots(t),['#104f72','#9b3b0a'])):
    ax.text(.02,.94,'(a)' if j==0 else '(b)',transform=ax.transAxes,
            ha='left',va='top',fontsize=8.5)
    ax.axhline(0,c='0.5',lw=.55)
    ax.plot(t/np.pi,y.imag*(1 if j==0 else 1000),color=color,lw=1.35)
    ax.scatter([0,1],[0,0],s=19,facecolor='white',edgecolor=color,lw=1,zorder=4)
    if j: ax.scatter(extra/np.pi,[0]*4,s=21,marker="D",linewidths=0,color=color,zorder=4)
    ax.set_ylim(-4.8,4.8)
    ax.set_yticks([-4,0,4])
    ax.set_ylabel([r'$\mathrm{Im}\,\lambda_+$',r'$10^3\,\mathrm{Im}\,\lambda_-$'][j],fontsize=10)
    ax.set_xlim(-.055,2.055)
    ax.spines[['top','right']].set_visible(False)
    ax.tick_params(length=2.5,width=.6,pad=2)
axes[-1].set_xticks([0,.5,1,1.5,2],['0','0.5','1','1.5','2'])
axes[-1].set_xlabel(r'$\theta/\pi$',fontsize=10,labelpad=1)
fig.savefig('crossings.pdf',metadata={"CreationDate":None})
