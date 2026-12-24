"""Finite evidence for coherent clock excursions. No simulated point is an infinite-rate proof."""
from fractions import Fraction
from pathlib import Path
import csv, math
import numpy as np
from scipy.special import jv,expit
base=Path(__file__).resolve().parent
A=1/8; b=(math.sqrt(5)-1)/2; P=2; eta=.06
def G(t):
    z=abs(t)
    if z<=.5:return 1.
    if z>=.75:return 0.
    v=(z-.5)*4
    return expit(1/v-1/(1-v))
def dist(x):return abs(x-np.rint(x))
def E(x):return np.exp(2j*np.pi*np.remainder(x,1.))
def rows(m):
    h=np.arange(math.ceil(m*(b-A)),math.floor(m*(b+A))+1)
    s=np.arccos((h/m-b)/A)/(2*np.pi); speed=2*np.pi*A*np.sin(2*np.pi*s)
    a=(b-h/m)*s + A*np.sin(2*np.pi*s)/(2*np.pi)
    return h,s,speed,a
def target(m,xi):
    h,s,sp,a=rows(m);rho=.5+xi
    return np.sum((E(-1/8-s)+E(1/8+s+2*rho*h))/np.sqrt(m*sp))
def predicted(N,m,xi):
    h,s,sp,a=rows(m);rho=.5+xi;j=1-round(m*N*b); kap=m*N*b+j
    first=E(rho*h+N*m*a-1/8-kap*s)
    second=E(rho*h+N*m*(b-h/m-a)+1/8-kap*(1-s))
    return kap,np.sum((first+second)/np.sqrt(m*sp))
def bes(N,m,xi):
    rho=.5+xi;j=1-round(m*N*b);kap=m*N*b+j
    h=np.arange(math.floor(m*(b-A))-2,math.ceil(m*(b+A))+3)
    return kap, np.sqrt(N)*np.sum(E(rho*h)*jv(N*h+j,np.pi*m*A/np.sin(np.pi/N)))
def exact_direct(N,M,xi):
    n=np.arange(N,dtype=np.int64)
    v=np.zeros(N);v[1:]=np.cumsum(A*np.cos(2*np.pi*(n[1:]+xi)/N))  # bounded normalized phase increment x_n-b
    out={}
    for m in range(1,M+1):
        j=1-round(m*N*b);kap=m*N*b+j
        a=E(m*v-((j*n)%N)/N).sum()/np.sqrt(N)
        out[m]=kap,a
    return out
def power(m,kap,z,N=None):
    k=kap if N is None else (N/np.pi)*np.sin(np.pi*kap/N)
    return 8/P**3*k*k*G(kap/P)**2*abs(z)**2/m**2
def save(name,head,rows):
    with open(base/name,'w',newline='') as f:
        w=csv.writer(f);w.writerow(head);w.writerows(rows)
def search(M,xi,budgets):
    # Closest among genuine integer clocks to one finite product-torus box's center.
    # Sup norm is on primitive action coordinates, BEFORE multiplying by m.
    rho=.5+xi;actions={}
    for m in range(1,M+1):
        h,s,sp,a=rows(m)
        for hi,ai in zip(h,a):actions[Fraction(int(hi),m)]=ai
    best=(1.,None);out=[]
    for N0 in range(1024,max(budgets)+1,16384):
        n=np.arange(N0,min(N0+16384,max(budgets)+1))
        score=dist(n*b)
        for r,a in actions.items():score=np.maximum(score,dist(n*a+rho*float(r)))
        # checkpoints can lie within this chunk
        for B in budgets:
            if N0<=B<n[-1]+1:
                stop=B-N0+1;j=int(np.argmin(score[:stop]));cand=(score[j],int(n[j]));out.append((B,*min(best,cand),len(actions)+1))
        j=np.argmin(score);best=min(best,(score[j],int(n[j])))
    return out
if __name__=='__main__':
    theo=[];data=[]
    for xi in [0.,.25,.5]:
        su=0.;gcnt=0
        for m in range(1,2049):
            if min(dist(m*(b-A)),dist(m*(b+A)))>eta:
                su+=power(m,1,target(m,xi));gcnt+=1
            if m in [4,8,16,32,64,128,256,512,1024,2048]:theo.append([xi,m,gcnt,su])
        for M in [3,6,12]:
            for budget,score,N,d in search(M,xi,[32768,262144,1048576]):
                # Finite rows use all m<=M. Good-only targets above are a separate test.
                direct=exact_direct(N,M,xi);q0=q1=q2=q3=0.;delta=0.
                for m in range(1,M+1):
                    q0+=power(m,1,target(m,xi))
                    k,z=predicted(N,m,xi);q1+=power(m,k,z)
                    k,z=bes(N,m,xi);q2+=power(m,k,z,N)
                    kd,zd=direct[m];q3+=power(m,kd,zd,N)
                    delta=max(delta,abs(abs(z)-abs(zd)))
                data.append([xi,M,budget,d,N,score,q0,q1,q2,q3,delta])
    save('recurrence-target.csv',['trigger','M','good_count','constructed_torus_row_sum_not_actual_clock'],theo)
    save('recurrence-clocks.csv',['trigger','M','search_budget','torus_dimension','N_selected','max_phase_gap_cycles','torus_target','saddle_sum_at_N','Bessel_at_N','direct_period_fold_at_N','max_abs_scaled_amplitude_gap_Bessel_vs_direct'],data)
    for r in data:
        if r[2]==1048576:print(r)
    print('target ends',*[r for r in theo if r[1]==2048])
