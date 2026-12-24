#!/usr/bin/env python3
"""Finite coherent target boxes for the half-sample theorem, not realized clock rates.
Analytic reference uses only Gamma; root quadrature is the explicit cosine level sum.
"""
import csv,sys
import numpy as np
from math import sqrt,pi,gamma,log
A=1/8; P=2; b=sqrt(2)/3; eta=1/16
c=-sqrt(A)*gamma(5/4)/gamma(7/4)
def dist(t): return abs(t-round(t))
def main():
    en=0.;harm=0.;good=0;maxerr=0.;acc=[]
    for m in range(1,8193):
        if min(dist(m*(b-A)),dist(m*(b+A)))>=eta:
            h=np.arange(int(np.floor(m*(b-A)))+1,int(np.ceil(m*(b+A))))
            if len(h):
                z=(h/m-b)/A
                s=np.arccos(z)/(2*pi)
                d=1/np.sqrt(2*pi*A*np.sqrt(1-z*z))
                Lm=np.sum(2*d*np.cos(2*pi*(s+1/8)))/m
            else:Lm=0.
            good+=1;harm+=1/m;en+=(8/P**3)*Lm**2/m;acc.append(abs(Lm-c))
        if m in (64,256,1024,4096,8192):
            row=dict(M=m,good_count=good,good_harmonic_weight=harm,steered_finite_target=en,target_div_logM=en/log(m),analytic_root_limit=c,max_recent_good_root_error=max(acc[-max(1,len(acc)//2):]),analytic_limsup_lower=4*c*c/P**3,elementary_limsup_lower=pi*A/P**3)
            if m==64:
                w=csv.DictWriter(sys.stdout,fieldnames=list(row));w.writeheader()
            w.writerow(row)
if __name__=='__main__':main()
