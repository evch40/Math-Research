"""Exact reference controller for the finite five-site results in Four.pdf.

from Controller import Policy
policy = Policy(32, "half")     # or "open"
print(policy.sites, policy.limit)
location = policy.locate(read, "0.00000035")

read((x1,y1),(x2,y2)) returns the measured CHANGE in resistance for that
pair, preferably as Fraction or a decimal string, not a binary float.
The second argument to locate is a bound on the absolute error per change.
The result is an unordered bond described by its two endpoints, or None
for healthy. This is a software reference, not a circuit driver.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import combinations
from FourAdaptive import cases, children, cliques, mesh, pairs, upper
from SevenPolicy import SLABS, blocked, intersect
from verify_mesh import edge_order


def index(values):
    """Sorted endpoints and a bit mask for each initial segment of them."""
    order=sorted(range(len(values)),key=values.__getitem__)
    masks=[0]
    for i in order:
        masks.append(masks[-1] | (1<<i))
    return [values[i] for i in order],masks


def indices(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask-=b


class Policy:
    def __init__(self,n,kind):
        if kind not in ('half','open') or (n,kind=='half') not in cases:
            raise ValueError('Use n in 7,8,10,16,32 and half or open.')
        self.n=n
        self.half=kind=='half'
        self.slabs=(n==7 and self.half)
        z,self.prefix,_=cases[n,self.half]
        self.sites=((0,0),(n-1,0),(0,n-1),(n-1,n-1),(z%n,z//n))
        self.labels=[((x%n,x//n),(y%n,y//n)) for x,y in edge_order(n)]+[None]
        W,self.U,self.L=mesh(n)
        if not self.half:
            self.L=self.U
        self.X,d=upper(n,self.half,W,self.U,self.L)
        self.limit=d/2
        self.ranges=[(1/(self.limit*l),1/(self.limit*u))
                     for l,u in zip(self.L+[1],self.U+[1])]
        self.first=[(index([l*x[p] for x,(l,u) in zip(self.X,self.ranges)]),
                     index([u*x[p] for x,(l,u) in zip(self.X,self.ranges)]))
                    for p in range(10)]
        self.graph={}
        self.cache={}

    def graph_at(self,P):
        if P not in self.graph:
            _,H,bad=children(self.X,self.U,self.L,2*self.limit,P)
            self.graph[P]=H,bad
        return self.graph[P]

    def third(self,P,F):
        H,bad=self.graph_at(P)
        if self.slabs:
            # Conditional safety at the actual two observed reports.
            for k in H:
                R=[(-1,1023)]
                for h in range(10):
                    if h in P or h==k:
                        continue
                    B=[]
                    for i,j in combinations(F,2):
                        if (bad[k].get((i,j),0)>>h)&1:
                            v=blocked(self.X[i],self.X[j],*F[i],*F[j],k,h)
                            if v:
                                B.append(v)
                    R=intersect(R,sorted(B))
                    if not R:
                        return k
        else:
            key=frozenset(F)
            if key in self.cache:
                return self.cache[key]
            for k in H:
                for D in cliques(H[k],set(F)):
                    union=0
                    for i,j in combinations(D,2):
                        union |= bad[k][i,j]
                    if union==1023:
                        break
                else:
                    self.cache[key]=k
                    return k
        raise ValueError('No safe third query; check the model.')

    def locate(self,read,error):
        r=Q(error)/self.limit
        if not 0<=r<1:
            raise ValueError('Error must be nonnegative and strictly below limit.')
        history={}
        mask=(1<<len(self.X))-1

        def ask(p):
            nonlocal mask
            a,b=pairs[p]
            y=Q(read(self.sites[a],self.sites[b]))/self.limit
            history[p]=y
            A,B=y-r,y+r
            (a0,a1),(b0,b1)=self.first[p]
            mask &= a1[bisect_right(a0,B)] & ~b1[bisect_left(b0,A)]
            return y

        def clip(F,p):
            y=history[p]
            A,B=y-r,y+r
            H={}
            for i,(l,u) in F.items():
                t=self.X[i][p]
                if t:
                    a,b=max(l,A/t),min(u,B/t)
                    if a<=b:
                        H[i]=(a,b)
                elif A<=0<=B:
                    H[i]=(l,u)
            if not H:
                raise ValueError('Observations outside model or error bound.')
            return H

        if self.slabs:
            y=ask(0)
            j=next(j for b,j in SLABS if 8*y<=b)
            ask(j)
            P=(0,j)
        else:
            P=self.prefix
            for p in P:
                ask(p)
        F={i:self.ranges[i] for i in indices(mask)}
        for p in P:
            F=clip(F,p)
        if len(F)>1 and len(P)==2:
            k=self.third(P,F)
            ask(k)
            F=clip(F,k)
        if len(F)>1:
            for h in range(10):
                if h in history:
                    continue
                s=sorted((self.X[i][h]*l,self.X[i][h]*u)
                         for i,(l,u) in F.items())
                if all(b+2*r<c for (_,b),(c,_) in zip(s,s[1:])):
                    ask(h)
                    F=clip(F,h)
                    break
        if len(F)!=1:
            raise ValueError('Ambiguity remained; check the model.')
        return self.labels[next(iter(F))]


def demo(n,kind):
    """End-to-end exact synthetic checks; not used in the proof."""
    p=Policy(n,kind)
    error=Q(49999,50000)*p.limit
    counts={}
    for i,label in enumerate(p.labels):
        a,b=p.ranges[i]
        samples=[a] if a==b else [a,(a+b)/2,b]
        for t,scale in enumerate(samples):
            order=[]
            def read(u,v):
                j=pairs.index((p.sites.index(u),p.sites.index(v)))
                assert j not in order
                sign=1 if ((i+7*t)>>len(order))&1 else -1
                order.append(j)
                return p.X[i][j]*scale*p.limit+sign*error
            result=p.locate(read,error)
            assert result==label and len(order)<=(5 if n==7 and kind=='open' else 4)
            counts[len(order)]=counts.get(len(order),0)+1
    print(n,kind,'queries:trials',sorted(counts.items()),'PASS',flush=True)


if __name__=='__main__':
    for n in (7,8,10,16,32):
        for kind in ('half','open'):
            demo(n,kind)
