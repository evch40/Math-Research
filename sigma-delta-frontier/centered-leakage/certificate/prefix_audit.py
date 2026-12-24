"""EXACT rational plateau bits, arbitrary starts, and adversarial aliases in prefix period recovery."""
from fractions import Fraction as F
from pathlib import Path
import math,csv,hashlib
N=1700;QMAX=850
def atomic(p,q):
 word=[n*p//q-(n-1)*p//q for n in range(1,q+1)];D=48**q-47**q
 # Form discounted cyclic sum, then follow all q states with integer recurrence.
 wl=0;pw=48**q
 for h in range(q):
  wl+=pw*word[-1-h];pw=(pw//48)*47
 assert wl%48==0
 z=wl;lo=hi=z
 for b in word:
  z=47*(z//48)+b*D;lo=min(lo,z);hi=max(hi,z)
 assert z==wl
 delta=((F(hi,D)+1+F(lo,D))/2)/48
 v0=48*delta-F(wl,D);assert 0<=v0<1
 return word,delta,v0
def data(v,dt,n):
 den=math.lcm(v.denominator,dt.denominator);x=int(v*den);d=int(dt*den);s=[]
 for _ in range(n):
  x=47*x+48*d;d*=48;den*=48;b=x>=den;x-=int(b)*den;s.append(int(b))
 return s
def minperiod(x):
 n=len(x);b=[0]*n
 for i in range(1,n):
  j=b[i-1]
  while j and x[i]!=x[j]:j=b[j-1]
  if x[i]==x[j]:j+=1
  b[i]=j
 k=n-b[-1];assert all(x[i]==x[i%k] for i in range(n));return k
def main():
 out=[]
 for p,q in [(1,2),(2,5),(1,29),(8,65),(117,256),(249,503),(423,850),(1,851),(337,997),(1,2003),(2000,4001)]:
  assert math.gcd(p,q)==1;w,d,v0=atomic(p,q)
  for name,v in [('zero',F(0)),('half',F(1,2)),('almost_one',F(1023,1024)),('cycle_end',v0)]:
   bits=data(v,d,N);match=None
   for i in range(q):
    # Rotated mechanical suffix check, FMA bits first, then compare to repeated word.
    if all(b==w[(i+k)%q] for k,b in enumerate(bits)):match=i;break
   k=minperiod(bits);assert match is not None
   if q<=QMAX:assert k==q
   o=dict(p=p,q=q,reset=name,prefix=N,min_compatible_period=k,chosen_period=(k if k<=QMAX else ''),mode=('period' if k<=QMAX else 'mean'),chosen_matches_true=bool(k==q and k<=QMAX),rotation_index=match,bit_sha=hashlib.sha256(bytes(bits)).hexdigest())
   out.append(o)
 print(len(out),'tests; in-support failures',sum(r['q']<=QMAX and not r['chosen_matches_true'] for r in out),'excluded aliases',[(r['p'],r['q'],r['reset'],r['chosen_period']) for r in out if r['q']>QMAX and r['mode']=='period'])
 with Path('prefix-audit.csv').open('w',newline='') as f:
  wr=csv.DictWriter(f,fieldnames=list(out[0]));wr.writeheader();wr.writerows(out)
if __name__=='__main__':main()
