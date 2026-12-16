"""Exact local constraints for SG(6t+5,3t+1), t >= 3.
The endpoint pairs of every affine expression below are its values at
t=3 and t=4. No search limit or numerical pruning is used.
"""
from functools import cache
from itertools import product

SHIFTS = {"A": (2, 3, -2), "B": (0, 3, -2),
          "C": (0, 1, -2), "D": (0, -1, -2)}
TYPES = ("AA3", "BB3", "CC3", "DD3", "DD1", "BA3", "CA3", "CB3", "DC1", "DC3")
SPAN = 10
def pos(v, i, t):
    a, x = v
    j, k = divmod(i, 3)
    return (k+1-x)*(2*t+2) - 1 + SHIFTS[a][k] + j*(6*t+5)

def affine_nonnegative(vals):
    a, b = vals
    return b >= a >= 0

def bound(diff, length):
    return (all((d-l)%2 == 0 for d,l in zip(diff,length))
            and all(affine_nonnegative([l+s*d for d,l in zip(diff,length)])
                    for s in (1,-1)))

def connect(P, Q, h):
    # Direct bridge
    for j in range(Q[1]-P[1]-3, Q[1]-P[1]+4):
        if all(bound([pos(Q,i+j,t) - pos(P,i,t) for t in (3,4)], h)
               for i in range(3)):
            return True
    # Collapse bridge
    for i, j in product(range(3), repeat=2):
        total = [pos(P,i+2,t)-pos(P,i+1,t)+pos(Q,j+2,t)-pos(Q,j+1,t)
                 for t in (3,4)]
        if not affine_nonnegative([2*l-u for l,u in zip(h,total)]):
            continue
        e = [3*l-u for l,u in zip(h,total)]
        d = (Q[1]-P[1]+i-j)//3
        for r in range(d-2,d+3):
            if bound([pos(Q,j+3*r,t)-pos(P,i,t) for t in (3,4)], e):
                return True
    return False

@cache
def ok(a,b,dx,h):
    return connect((a,0),(b,dx),h)

def possible(P,Q,h):
    return ok(P[0],Q[0],Q[1]-P[1],h)
def eid(s,x):
    return 10*x+1+TYPES.index(s)
def edges():
    for typ in TYPES:
        a,b,c = typ
        for x in range(SPAN+1):
            p,q = (a,x),(b,x+int(c))
            assert possible(p,q,(1,1))
            yield (p,q,eid(typ,x))
            yield (q,p,-eid(typ,x))

def clauses():
    ed = list(edges())
    ans=set()
    for u,v,i in ed:
        for v1,w,j in ed:
            if v!=v1 or u==w: continue
            for a,b,k in ed:
                if abs(k) in (abs(i),abs(j)):continue
                for h in range(0,7,2):
                    if (possible(w,a,(h,h)) and possible(b,u,(6-h,8-h))
                       or possible(w,a,(6-h,8-h)) and possible(b,u,(h,h))):
                        c=tuple(sorted((i,j,k),key=abs))
                        ans.add(c if c[0]>0 else tuple(-x for x in c))
                        break
    return sorted(ans)
def direct_small(t):
 from itertools import combinations
 n,k = 6*t+5,3*t+1
 words = [sum(1<<v for v in S) for S in combinations(range(n),k)
          if all((v+1)%n not in S for v in S)]
 seeds = {1:['0003','0102','0111'],2:['0001002','0010002','0010011','0010101']}
 def pattern(u):
    ans=[]
    for i in range(n):
       if u>>i&1:
          j=2
          while not (u>>((i+j)%n)&1):j+=1
          ans.append(str(j-2))
    x=''.join(ans)
    return any(s in x+x for s in seeds[t])
 V={v for v in words if pattern(v)}
 N={v:{w for w in words if not v&w} for v in words}
 edges={}
 for u,v in combinations(sorted(V),2):
    if not u&v:
      e=len(edges)//2+1
      edges[u,v]=e;edges[v,u]=-e
 H={v:[{v}] for v in V}
 for v in V:
   for _ in range(t):
     H[v].append({b for w in H[v][-1] for a in N[w] for b in N[a]})
 C=set()
 for v in V:
   for u,w in combinations(V&N[v],2):
     for j in range(t+1):
       for a in H[w][j]&V:
         for b in H[u][t-j]&V&N[a]:
           c=tuple(sorted((edges[u,v],edges[v,w],edges[a,b]),key=abs))
           C.add(c if c[0]>0 else tuple(-x for x in c))
 return sorted(C)
# A pair of signed literals already true forces the third one false.
def check(C,initial):
    from collections import defaultdict
    watch = defaultdict(list)
    for x,y,z in C:
        for a,b,c in ((x,y,z),(y,z,x),(z,x,y)):
            for s in (1,-1):
                watch[s*a].append((s*b,s*c))
    nodes=0
    def search(A):
        nonlocal nodes
        nodes+=1
        todo=list(A)
        while todo:
            p=todo.pop()
            if -p in A: return
            for b,c in watch[p]:
                if b in A and -c not in A:
                    if c in A:return
                    A.add(-c);todo.append(-c)
                if c in A and -b not in A:
                    if b in A:return
                    A.add(-b);todo.append(-b)
        score=defaultdict(int)
        for p in A:
            for b,c in watch[p]:
                if b not in A and -b not in A and c not in A and -c not in A:
                    score[abs(b)] +=1; score[abs(c)] +=1
        if not score:
            for c in C:
                if not A.intersection(c) and not A.intersection(-v for v in c):
                    score[abs(c[0])]=1
                    break
        if not score: raise RuntimeError("unresolved")
        j = max(score,key=lambda v:(score[v],-v))
        search(A|{j}); search(A|{-j})
    search(initial)
    return nodes

if __name__=="__main__":
    for t in (1,2):
        C=direct_small(t)
        print("t =",t,":",len(C),"triples;",check(C,{1}),"DPLL nodes; impossible.")
    C=clauses()
    print("t >= 3:",len(C),"triples;",check(C,{eid("DD1",2),eid("DD1",3)}),"DPLL nodes; forced alternation.")

