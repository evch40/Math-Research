"""Exact Laurent certificate for odd g. All checks are assertions."""
from collections import Counter
from fractions import Fraction

if not __debug__:
 raise RuntimeError("Run without -O: assertions are the certificate")
# c + p*x + q*y for arbitrary nonnegative integers x,y
class Lin(tuple):
 def __new__(cls,c,p=0,q=0):
  return c if isinstance(c,cls) else tuple.__new__(cls,(c,p,q))
 def __add__(a,b):
  b=Lin(b); return Lin(a[0]+b[0],a[1]+b[1],a[2]+b[2])
 __radd__=__add__
 def __neg__(a): return Lin(-a[0],-a[1],-a[2])
 def __sub__(a,b): return a+(-b)
 def __rsub__(a,b): return -a+b
 def __mul__(a,b):
  assert isinstance(b,int)
  return Lin(a[0]*b,a[1]*b,a[2]*b)
 __rmul__=__mul__

def le(a,b):
 d=Lin(b-a)
 if min(d)>=0: return True
 if d[0]<0 and d[1]<=0 and d[2]<=0: return False
 raise ValueError(('subdivide',a,b,d))

def eq(a,b): return le(a,b) and le(b,a)
def parity(t):
 c,p,q=Lin(t)
 assert p%2==q%2==0
 return c%2
def f(a,b): return ((a,b,1,()),)
def b(a,z): return ((z,a,-1,()),)
def e(a,*drop): return ((a,a,1,drop),)
def u(a): return e(a,0)
def d(a): return e(a,0,2)
def T(w,a,r,b): return w,(a,r,b)
def S(w,a): return w,(a,None,())

def master(h):
 g=2*h+1
 J=u(-2)
 H=b(g-2,5)
 return [
 T(1,f(0,h-2)+u(h-1)+f(h+2,g-2),-1,b(g-1,h+1)+u(h-2)+b(h-3,-1)),
 T(1,f(0,h-3)+u(h-2)+f(h+1,g-2),-3,b(g-1,h+2)+u(h-1)+b(h-2,-1)),
 T(-1,u(0)+f(3,h),h+1,f(h+1,g-1)+u(0)+f(3,g-1)),
 T(-1,u(0)+f(3,g-2),-3,b(g-1,h+2)+u(h-1)+b(h-2,-1)),
 T(1,J,-3,b(g-3,-1)+u(-4)+b(g-5,1)),
 T(-h,u(0)+f(3,h+1),h+2,f(h+2,g)+u(1)+f(4,g-1)),
 T(h,u(0)+f(3,h),h+1,f(h+1,g-2)+u(-1)+f(2,g-1)),
 T(-1,J,-3,b(g-3,h+2-g)+u(h-1)+b(h-2,1)),
 S(1-h,d(0)+f(5,2*g-1)),
 T(-2,J,-3,b(g-3,0)+u(1)+f(4,g-1)),
 T(2,J,-3,b(g-3,4)+u(1)+f(0,g-1)),
 T(1,J,-3,b(g-3,1)+u(0)+f(3,g-1)),
 T(-1,J,-3,b(g-3,3)+u(0)+f(1,g-1)),
 S(-1,H+d(0)+f(-1,g-1)),
 S(1,H+u(2)+u(-1)+f(0,g-1)),
 S(-1,b(g-2,4)+d(-1)+f(0,g-1)),
 S(-h,u(0)+u(3)+f(6,2*g-1)),
 S(-2,e(0,2)+e(5,g-5)+f(6,2*g-1)),
 S(-3,J+f(1,g-2)+b(g-3,h+1)+u(h-2)+b(h-3,-1)),
 S(3,J+f(1,g-2)+u(-5)+b(g-6,-1))
 ]

def project(g,j,W):
 # three separate Laurent coordinates of (1-z^2) p(W)
 out=Counter()
 t=Lin(0)
 for l,r,s,drop in W:
  l=Lin(l);r=Lin(r)
  assert le(l,r+1) and le(-g,l) and le(r,2*g-1)
  for bit in [-1,0,1]:
   v=j+bit
   # q in [l,r] hits row v exactly at q=v+ag-2u, 0<=u<h.
   # v in [-1,g], -g<=l<=r<=2g-1, so -2..3 suffices.
   for a in range(-2,4):
    hi=v+g*a; lo=hi-g+3
    if le(hi+1,l) or le(r+1,lo): continue
    first=l+parity(l-lo) if le(lo,l) else lo
    last=r-parity(r-hi) if le(r,hi) else hi
    if s==1: start,end=first-l,last-l+2
    else: start,end=r-last,r-first+2
    out[bit,t+start]+=1
    out[bit,t+end]-=1
    for u0 in drop:
     assert eq(l,r)
     if eq(hi,l+u0):
      out[bit,t]-=1
      out[bit,t+2]+=1
  t+=r-l+1
 return t,{k:w for k,w in out.items() if w}

def concat(x,a):
 # the last two letters from x can overlap the first two of a,
 # so ensure coefficients are added
 return x[0]+a[0],add([(1,0,x),(1,x[0],a)])
def add(parts):
 val=Counter()
 for s,q,w in parts:
  for (k,u),v in w[1].items():val[k,u+q]+=s*v
 return {k:w for k,w in val.items() if w}
def rev(x):
 return x[0],{(k,x[0]+1-u):-w for (k,u),w in x[1].items()}
def seam(x,a,y):
 return add([(-1,0,x),(1,0,a),(-1,x[0],a),(1,a[0],y)])
def equiv(x,a,y=None,b=None):
 def variants():
  if y is None:
   yield (x,a,None,None)
   yield (rev(x),rev(a),None,None)
  else:
   yield (x,a,y,b)
   yield (y,b,x,a)
   yield (rev(x),rev(b),rev(y),rev(a))
   yield (rev(y),rev(a),rev(x),rev(b))
 for X,A,Y,B in variants():
  entries=[(0,i,u,w) for (i,u),w in seam(X,A,Y or X).items()]
  if Y is not None:
   entries.extend((1,i,u+A[0],w) for (i,u),w in seam(Y,B,X).items())
  q=min((u for l,i,u,w in entries),default=Lin(0))
  for s in [-1,1]:
   yield tuple(sorted((l,i*s,u-q,w) for l,i,u,w in entries))

def flags(h,i,j):
 g=2*h+1
 a=le(j,h-3) or eq(j,g-1)
 b=le(h-1,j) and le(j,g-4)
 if i=='A': return '-' if a else '+' if b else '.'
 if i in 'BD': return '+' if a else '.'
 if i=='C': return '-' if le(1,j) and le(j,g-3) else '.'
 if i=='E': return '+' if a or b else '.'
 if i=='F': return '-' if le(2,j) and le(j,g-2) else '.'
 if i=='G': return '-' if le(j,g-2) else '.'
 if i=='H': return '+' if le(j,g-4) or eq(j,g-1) else '.'
 if i=='K' and eq(j,g-1): return '-'
 assert i in 'JKLM'
 return '+' if le(2-(i in 'LM'),j) and le(j,g-4) and not eq(j,h-1) else '.'

def signature(h,tag,i,j):
 g=2*h+1
 if le(j,-1): j+=g
 assert le(0,j) and le(j,g-1)
 wt,(A,r,B)=master(h)[ord(i)-65]
 x,a,b0=[project(g,j,w) for w in [f(0,g-1),A,B]]
 if r is None:
  assert tag=='C' and not B
  return min(equiv(x,a))
 if le(r,-1): r+=g
 y=project(g,j,b(r,r-g+1))
 flag=flags(h,i,j)
 if flag=='.':
  assert tag=='U'
  return min(equiv(x,a,y,b0))
 assert tag in ('L','C')
 if tag=='C':
  return min(equiv(y,concat(b0,a))) if flag=='+' else min(equiv(x,concat(a,b0)))
 return min(equiv(x,concat(x,a),y,b0)) if flag=='+' else min(equiv(x,a,y,concat(y,b0)))

# A packet is compared at each i separately; a starred packet is
# one group joining all the members of the ranges, with first as anchor.
def packets(h,i):
 g=2*h+1
 def p(*args):
  return [(s,Lin(j)) for letters,J in args for s in letters
             for j in (J if isinstance(J,list) else [J])]
 def fixed(*args):
  return p(*args),Lin(0),Lin(0)
 def ran(a,z,*args):
  return p(*args),Lin(a),Lin(z)
 J=('JKLM',[i+2,g-5-i])
 K=[('JK',-4),('LM',[1,-4])]
 U=[
  fixed(('A',h-2),('C',-1)),
  fixed(('A',[-3,-2]),('J',-1)),
  fixed(('B',h-2),('C',0)),
  ran(h-1,g-2,('BD',i)),
  fixed(('C',-2),('E',h-2)),
  fixed(('D',h-2),('F',[1,-1])),
  fixed(('EH',-3)),fixed(('EH',-2)),fixed(('F',0),('G',-1)),
  fixed(('JK',0)),fixed(('JK',1)),fixed(('JKLM',h-1)),
  fixed(('JK',-3),('LM',[0,-3])),fixed(('J',-2),('L',[-2,-1])),
  fixed(('K',-2),('M',[-2,-1]))
 ]
 L=[
  fixed(('A',[-1,g-4]),('CG',[h-2,h+1]),('EH',0),('F',[h-1,h+2])),
  ran(0,h-4,('A',[i,g-5-i]),('CG',[h-3-i,h+2+i]),('EH',i+1),('F',[h-2-i,h+3+i])),
  fixed(('A',[h-3,h-1]),('G',[0,-2]),('H',h-2)),
  fixed(('B',-1),('H',g-4),*K),
  ran(0,h-4,('B',i),('H',g-5-i),J),
  fixed(('B',h-3),('H',h-1)),
  fixed(('CG',[h-1,h]),('EH',-1),('F',[h,h+1]),('K',-1)),
  fixed(('D',-1),('E',g-4)),
  ran(0,h-3,('D',i),('E',g-5-i))
 ]
 C=[
  fixed(('A',[0,g-5]),('B',0),('D',1),('NOP',g-5),('P',2),
        ('S',[0,g-6]),('T',[0,g-7]),('JKLM',[2,g-5])),
  ran(1,h-4,('A',[i,g-5-i]),('B',i),('D',i+1),('NOP',[g-5-i,i+2]),
      ('S',[i,g-6-i]),('T',[i,g-7-i]),J),
  fixed(('A',[h-3,h-1]),('B',h-3),('E',-5),('G',[0,-2]),('H',h-2),('I',[0,1]),('Q',[0,2]),('S',[h-3,h-2])),
  fixed(('A',[-4,-1]),('B',-1),('NOP',-4),('O',0),('S',[-5,-1]),('T',-1),*K),
  fixed(('DN',0),('P',1),('T',-6)),fixed(('DN',-1),('P',0),('T',-5)),
  fixed(('E',-4),('H',h-1),('I',[2,-1]),('Q',[3,-1]),('R',[0,2])),
  fixed(('K',-1),('NOP',-3),('N',-2)),
  fixed(('NO',1)),fixed(('NO',2)),fixed(('NOP',h-1),('R',1),('T',h-3)),
  fixed(('OP',-2)),fixed(('OP',-1)),
  fixed(('ST',-4)),fixed(('ST',-3)),fixed(('ST',-2))
 ]
 stars=[
  [fixed(('Q',1),('EH',-1)),ran(1,h-1,('CG',i)),ran(h,g-3,('CG',i)),
    ran(0,h-3,('EH',i)),ran(h-1,g-6,('E',i)),ran(2,h-1,('F',i)),ran(h,g-2,('F',i))],
  [fixed(('I',3)),ran(h,g-4,('H',i)),ran(4,h-1,('IQ',i)),ran(h,g-2,('IQ',i)),
   ran(3,h-1,('R',i)),ran(h,g-1,('R',i))]
 ]
 for tag,ls in zip('ULC',[U,L,C]):
  for r in ls:
   yield tag,False,[r]
 for r in stars:
  yield 'C',True,r

H=Lin(0,1,0)
I=Lin(0,0,1)

def sub(t,h,i=0):
 a,p,q=t
 return Lin(a+p*h+q*i)

def cover():
 # Equalities of formal endpoint multisets give the exact range partition.
 cnt=Counter()
 weights=[w for w,_ in master(Fraction(-1,2))]
 for tag,broad,ls in packets(H,I):
  s=0
  for terms,a,b0 in ls:
   for letter,j in terms:
    assert a[2]==b0[2]==0
    assert abs(j[2])==1 or a==b0
    l,r=sub(j,H,a),sub(j,H,b0)
    if j[2]==-1:l,r=r,l
    g=H*2+1
    if le(sub(r,5+H),-1): l+=g; r+=g
    assert le(0,sub(l,5+H)) and le(sub(l,5+H),sub(r+1,5+H))
    assert le(sub(r,5+H),sub(g-1,5+H))
    cnt[tag,letter,l]+=1
    cnt[tag,letter,r+1]-=1
    count=sub(b0-a+1,Fraction(-1,2))[0] if broad else 1
    s+=weights[ord(letter)-65]*count
  assert s==0,(tag,ls,s)
 expected=Counter({Lin(0):1,2*H+1:-1})
 for letter,(w,(_,r,_)) in zip('ABCDEFGHIJKLMNOPQRST',master(H)):
  def cols(tag): return Counter({u:v for (t,s,u),v in cnt.items() if t==tag and s==letter})
  if r is None:
   assert cols('C')==expected and not cols('L') and not cols('U')
  else:
   assert cols('C')==cols('L')
   mix=cols('U')
   mix.update(cols('L'))
   assert mix==expected,(letter,mix)

def cones(a,b0):
 # (h,i) with h>=5 and i=a,...,b0, partitioned by free variables.
 if a==b0:
  for e0 in range(2):
   h=5+e0+2*H
   yield h,sub(a,h)
 else:
  c,p,q=b0-a
  assert p==1 and q==0 and c>=-5
  for e0 in range(2):
   h=5+e0+2*H
   for t in range(c+5):
    yield h,sub(a,h)+t
   for e1 in range(2):
    x=e0+2*H; y=e1+2*I
    h=5+x+y
    yield h,sub(a,h)+c+5+x

def check(tag,terms,h,i):
 try:
  keys=[signature(h,tag,c,sub(j,h,i)) for c,j in terms]
 except ValueError as e0:
  _,a,b0,d=e0.args[0]
  assert d[1]*d[2]>=0,(a,b0,tag,terms,h,i)
  j=1 if d[1] else 2
  def move(z):
   return sub(z,0,I) if j==1 else sub(z,H,0)
  return check(tag,terms,move(h),move(i))+check(tag,terms,h+h[j],i+i[j])
 assert len(set(keys))==1,(tag,terms,h,i,[(c,sub(j,h,i))for (c,j),k in zip(terms,keys)if k!=keys[0]])
 return 1

def verify():
 cover()
 n=Counter()
 for tag,star,ls in packets(H,I):
  anchor=ls[0][0][:1] if star else []
  for terms,a,b0 in ls:
   for h,i in cones(a,b0):
    n[tag]+=check(tag,anchor+terms,h,i)
 print('symbolic comparison',n)

def five():
 def encode(x):
  return tuple(((1<<int(c))|(1<<((int(c)+2)%5)))if c.isdigit()else 0 if c=='-' else 1<<(ord(c)-97)for c in x)
 txt="""1 04d 04321 23b
4 043c 10432 1e
4 04c3 43210 e1
1 04c3 43210 4d
4 01e 04321 01e
3 04d 04321 0e1
1 01a 21043 21e
2 012a 10432 1e
1 01c 43210 43e
3 012a 43210 4d
4 0123e 10432 b
2 0123b 04321 e
4 01234-
1 0123be
4 0123eb"""
 def parse(l):
  a=l.split();w=int(a[0])
  if len(a)==4:return w,(encode(a[1]),int(a[2][0]),encode(a[3]))
  return w,(encode(a[1]),None,())
 return [parse(l)for l in txt.splitlines()]

def flag5(letter,j):
 k=letter+str(j)
 if k in 'B1 B2 G1 I2 J2'.split():return '+'
 if k in 'A1 A2 C1 D1 E0 G3 H1 H3 I4 J0 J1 K1 K2 K3 K4 L1 L2 L3 L4'.split():return '-'
 return '.'

def direct(g):
 h=g//2
 def I(q):
  return sum(1<<((q+2*i)%g) for i in range(h))
 def actual(W):
  return tuple(I(q)-sum(1<<((q+r)%g) for r in drop) for l,u,s,drop in W
                for q in (range(l,u+1) if s==1 else range(u,l-1,-1)))
 rows=five() if g==5 else [(w,(actual(a),r,actual(v))) for w,(a,r,v)in master(h)]
 totals=Counter()
 trans=sing=0
 for ix,(w,(A,r,B)) in enumerate(rows):
  letter=chr(ix+65)
  P=tuple(I(i) for i in range(g))
  Q=tuple(I(r-i) for i in range(g)) if r!=None else ()
  if Q: trans+=w
  else: sing+=w
  assert len(A)+len(B)==2*g-4
  # At most two full periods test all seams, incl. zero repetitions.
  for m in range(3):
   for t in range(3):
    v=P*m+A+Q*t+B
    assert all(0<=a<2**g and a&(a<<1|a>>(g-1))==0 for a in v)
    assert all((a&b0)==0 for a,b0 in zip(v,v[1:]+v[:1]))
    assert all(sum((a>>j)&1 for a in v)==(m+t*bool(Q)+2)*h-2 for j in range(g))
  for j in range(g):
   def proj(W):
    D=Counter()
    for u,v in enumerate(W):
     for bit in [-1,0,1]:
      if v&(1<<((j+bit)%g)):
       D[bit,Lin(u)]+=1
       D[bit,Lin(u+2)]-=1
    return Lin(len(W)),{k:v for k,v in D.items() if v}
   x,a,y,c=map(proj,(P,A,Q,B))
   def record(tag,*args):
    totals[tag,min(equiv(*args))]+=w
   if r is None:
    assert not B
    record('C',x,a)
   else:
    sign=flag5(letter,j) if g==5 else flags(h,letter,j)
    if sign=='.':record('U',x,a,y,c)
    elif sign=='+':
     record('L',x,concat(x,a),y,c);record('C',y,concat(c,a))
    else:
     record('L',x,a,y,concat(y,c));record('C',x,concat(a,c))
 assert trans%g==0 and sing%g==g-1
 assert all(v%g==0 for v in totals.values())
 print('h =',h,Counter(tag for tag,k in totals))
for g in (5,7,9):
 direct(g)

verify()

