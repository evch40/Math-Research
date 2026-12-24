"""Finite-M exact-chaos variance diagnostics. Numerical quadrature, not infinite-tail certification."""
from clock_law_check import gg,montecarlo
from recurrence_check import np,P,rows,save,math
from scipy.integrate import quad
def W(k):return k*k*gg(k)**2
def scalar(k):return float(W(np.array([k]))[0])
def overlaps():
    # support of W is [-1.5,1.5]; for integer translations only 0,1,2 contribute
    a=[]
    for l in range(3):
        cuts=sorted({-1.5,-1.,0.,1.,1.5,*[x+l for x in [-1.5,-1.,0.,1.,1.5]]})
        a.append(sum(quad(lambda t:scalar(t)*scalar(t-l),x,y,epsabs=1e-13,epsrel=1e-13)[0] for x,y in zip(cuts,cuts[1:])))
    return a
def run(ticks):
    ov=overlaps(); t=np.arange(ticks)/ticks; Mset=[3,6,12,24,48,96,192]; trig=[0,.125,.25,.375,.5]; B=np.zeros(256);diag=0.; means=np.zeros(ticks);out=[]
    def V(d):return ov[0]+2*ov[1]*np.cos(2*np.pi*d)+2*ov[2]*np.cos(4*np.pi*d)
    for m in range(1,max(Mset)+1):
        h,s,sp,a=rows(m);w2=1/sp;c=32/(P**3*m**3);u=(m*np.arange(ticks))%ticks/ticks
        ht=sum(W(u+l) for l in [-2,-1,0,1]);means+=c/2*sum(w2)*ht
        diag+=c*c/8*np.sum(w2*w2*V(2*s))
        if len(h)>1:
            i,j=np.triu_indices(len(h),k=1);d=h[j]-h[i]
            np.add.at(B,d,c*c/2*w2[i]*w2[j]*(V(s[i]-s[j])+V(s[i]+s[j])))
        if m in Mset:
            for xi in trig:
                v=float(means.var()+diag+np.sum(B*(np.cos(2*np.pi*(xi+.5)*np.arange(len(B)))**2)))
                out.append([ticks,m,xi,float(means.mean()),float(means.var()),float(diag),float(B.sum()),float(B[1]),v])
    return out
if __name__=='__main__':
    c=run(4096);d=run(8192)
    out=[]
    for k,(a,b) in enumerate(zip(c,d)):out.append([*b,abs(b[-1]-a[-1])])
    save('trigger-variance.csv',['T_quadrature','M','trigger','Haar_mean','variance_of_conditional_mean','diagonal_variance','all_pair_weights','unit_diff_pair_weight','finite_Haar_variance','abs_change_quadrature_doubling'],out)
    for m in [3,6,12,48,192]:
        print(m,[(r[2],round(r[-2],9)) for r in out if r[1]==m], 'max pair gap', max(r[6] for r in out if r[1]==m))
