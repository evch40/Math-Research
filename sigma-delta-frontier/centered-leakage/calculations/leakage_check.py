"""Centered first-order leakage: population DC floor, independently by three methods.
Uses Python standard library only. Run in this directory: python leakage_check.py
Computes designed examples, not device measurements. The reported truncation bounds are analytic.
"""
import math, csv
from fractions import Fraction as F
from pathlib import Path
here=Path(__file__).resolve().parent

def jordan(N):
 z=[1.0]*(N+1); sieve=bytearray([1])*(N+1)
 for p in range(2,N+1):
  if sieve[p]:
   for k in range(p,N+1,p): z[k]*=1-p**-2
   for k in range(2*p,N+1,p): sieve[k]=0
 return z

def gcd_floor(ell,w):
 a=1-ell; L=math.log1p(-ell); Q=len(w)-1
 s=math.fsum(w[d]*math.log1p(-math.exp(d*L))**2 for d in range(1,Q+1))
 E=ell**4*s/(3*a*a); u=math.exp((Q+1)*L)
 return E,ell**4/(3*a*a)*u*u/((1-a*a)*(1-u)**2)

def plates(ell,Q):
 a=1-ell; la=math.log1p(-ell)
 pqs=[]
 for q in range(2,Q+1):
  v=ell*ell*math.exp((q-1)*la)/(-math.expm1(q*la))
  pqs.extend((p/q,v) for p in range(1,q) if math.gcd(p,q)==1)
 pqs.sort();x=ell/2;parts=[]
 for r,w in pqs:
  parts.append(4*w*((x+w/2-r)**2+w*w/12));x+=w
 u=ell**3/3 # contains both endpoint half-plateaus: 2*4*(ell/2)^3/3
 miss=math.exp(Q*la)*(ell*(Q+1)+a)/(1-math.exp((Q+1)*la))
 return math.fsum(parts)+u,miss

def pulse(a,p,q):
 e=1-a; word=[(n*p)//q-((n-1)*p)//q for n in range(1,q+1)]
 weighted=[sum(a**h*word[(n-h)%q] for h in range(q)) for n in range(q)]
 lo=e*max(weighted)/(1-a**q);hi=e+e*min(weighted)/(1-a**q)
 assert hi-lo==e*e*a**(q-1)/(1-a**q)
 return lo,hi,word

def bitchecks():
 data=[]
 for a in [F(7,8),F(31,32),F(99,100)]:
  for p,q in [(1,2),(1,3),(2,5),(3,8),(5,13)]:
   lo,hi,w=pulse(a,p,q)
   cyclic={tuple((w+w)[i:i+q]) for i in range(q)}
   for f in [F(1,4),F(1,2),F(3,4)]:
    delta=lo+(hi-lo)*f; x=delta-(1-a)/2
    for start in [F(0),F(1,2),F(1023,1024)]:
     # Stop when repeated q-blocks and corresponding states *provably* continue:
     # if one observed q-block and its limiting periodic state both lie inside
     # the same affine branch, convexity gives all future block decisions.
     v=start; history=[];n=0
     while n<2000:
      old=v;bits=[]
      for j in range(q):
       z=a*v+delta;bit=z.numerator//z.denominator;v=z-bit;bits.append(bit)
      n+=q
      b=tuple(bits)
      if b in cyclic:
       vst=(v-a**q*old)/(1-a**q); t=vst
       for j in range(q):
        z=a*t+delta; bj=z.numerator//z.denominator
        if bj!=b[j]:break
        t=z-bj
       else:
        assert t==vst;break
     else:raise RuntimeError('No certificate')
     data.append(dict(leak=str(1-a),p=p,q=q,position=str(f),reset=str(start),
        nominal_dc=str(x),n_last_checked=n,block=''.join(map(str,b)),certified=True))
 return data

def write(fn, rows):
 with (here/fn).open('w',newline='') as f:
  t=csv.DictWriter(f,fieldnames=rows[0]);t.writeheader();t.writerows(rows)
if __name__=='__main__':
 ds=[]
 for j in range(1,13):
  ell=2**-j;Q=math.ceil(32/ell);eg,tail=gcd_floor(ell,jordan(Q))
  ep,miss=plates(ell,Q) if j<=5 else ('','')
  ds.append(dict(leak=ell,jordan_cutoff=Q,dc_floor=eg,scaled=eg/ell**3,
        jordan_tail_bound=tail,independent_plateau_integral=ep,omitted_plateau_mass_bound=miss))
 write('leakage-floor.csv',ds);write('leakage-bit-check.csv',bitchecks())
 print('rows',len(ds),'scaled smallest leak',ds[-1]['scaled'])
