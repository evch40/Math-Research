#!/usr/bin/env python3
"""Exact integer-enclosure certificate for indistinguishable finite one-bit records.

Inputs x_0(s) = 1/2+sqrt(2)/32*(1-cos(2*pi*s))
and x_1(s)=x_0(s)+sqrt(2)/2**50, period P=4, common initial z=1/3.
No floating point; only floor/ceil arithmetic and exact integer square roots.
Prints exact dyadic lower bounds on the margin for either sign of a bias
change; each row includes the actual number of ones, verifying both streams
exactly by separate accumulator intervals. CSV decimal margins are convenience
figures using Decimal, never used in assertions.
"""
from functools import cache
from math import isqrt
from decimal import Decimal, getcontext
import csv,sys
Q=1<<192
def divup(x,d): return -((-x)//d)
def rat(n,d=1): return (n*Q//d,divup(n*Q,d))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[1],x[1]-y[0])
def scale(x,d): return (x[0]//d,divup(x[1],d))
def mul(x,y):
    a=[u*v for u in x for v in y]; return (min(a)//Q,divup(max(a),Q))
def sqrt_iv(x):
    assert x[1]>=0
    a=isqrt(max(0,x[0])*Q); b=isqrt(x[1]*Q)
    return (a,b+int(b*b<x[1]*Q))
@cache
def cosgrid(n,j):
    j%=n
    if not j: return rat(1)
    if 2*j==n: return rat(-1)
    if 4*j in (n,3*n): return rat(0)
    if n==3: return rat(-1,2)
    assert n%2==0
    c=sqrt_iv(scale(add(rat(1),cosgrid(n//2,j%(n//2))),2))
    return (-c[1],-c[0]) if n<4*j<3*n else c
def certify(n,periods):
    eps=scale(sqrt_iv(rat(2)),32); shift=scale(sqrt_iv(rat(2)),2**50)
    V0=V1=rat(1,3); old0=old1=0; on=0; margin=Q
    for j in range(1,periods*n+1):
        x=add(rat(1,2),mul(eps,sub(rat(1),cosgrid(n,j%n))))
        V0=add(V0,x); V1=add(V1,add(x,shift))
        k0,k1=V0[0]//Q,V1[0]//Q
        assert V0[1]//Q==k0 and V1[1]//Q==k1, "unresolved floor"
        bit0,bit1=k0-old0,k1-old1
        assert bit0==bit1 and bit0 in (0,1)
        on+=bit0;old0,old1=k0,k1
        lower=min(V0[0]-k0*Q,(k0+1)*Q-V0[1])
        assert lower>0
        margin=min(margin,lower//j)
    assert shift[1]<margin
    return (n,n*periods,on,margin,str(Decimal(margin)/Decimal(Q)))
if __name__=='__main__':
    getcontext().prec=12
    w=csv.writer(sys.stdout)
    w.writerow(('N','bits','ones_in_both','certified_bias_radius_numerator_over_2^192','radius_decimal_display_only'))
    for n in (12,16,24,32,96,128,192,256,384,512,768,1024,1536,2048,3072,4096,6144,8192):
        w.writerow(certify(n,32))

