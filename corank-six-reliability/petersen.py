"""Corank-six exact certificates: cores, contractions, masks and analytic bounds.

Python >= 3.10, standard library only. Run next to loads.cpp. All displayed
results are certificates for the mathematical statements in the accompanying paper.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, isqrt, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate. Do not use -O.")

N=1<<15
P=([(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]
   +[(i,i+5) for i in range(5)])
X=(0,1,40,1540,105,1226,235,1645,1662,1775,1023,4094,16125,16127,16383)
Y={5:122,6:3628,7:3629,9:7804}
small=(63,1583,1662,1775,1023,4094,16125,16127,16383)
limit={4:F(4913,4),5:F(2155),6:F(1950)}
threshold={4:8,5:4,6:3}
core_threshold={4:3,5:5,6:6}

def cubic():
    # At a processed vertex, attach some previously discovered vertices and
    # then introduce the requisite number of new neighbors, in discovery order.
    prev=[0]*10
    def rec(i,B,G):
        if i==10:
            yield G
            return
        if i>=B:
            return
        k=3-prev[i]
        C=[v for v in range(i+1,B) if prev[v]<3]
        for old in range(max(0,B+k-10),min(len(C),k)+1):
            for choice in combinations(C,old):
                t=B+k-old
                nbrs=choice+tuple(range(B,t))
                for v in nbrs: prev[v]+=1
                yield from rec(i+1,t,G+[(i,v) for v in nbrs])
                for v in nbrs: prev[v]-=1
    yield from rec(0,1,[])

def canonical(G):
    A=[[] for _ in range(10)]
    for u,v in G:
        A[u].append(v)
        A[v].append(u)
    def rec(vs,i):
        if i==10:
            idx={v:j for j,v in enumerate(vs)}
            yield tuple(sorted(tuple(sorted((idx[u],idx[v]))) for u,v in G))
            return
        rest=[u for u in A[vs[i]] if u not in vs]
        for p in permutations(rest):
            yield from rec(vs+p,i+1)
    return min(code for v in range(10) for code in rec((v,),0))

def cuts(G):
    return [sum(1<<i for i,(u,v) in enumerate(G) if ((S>>u)^(S>>v))&1)
            for S in range(1,512)]

def enumerate_cores():
    seen={canonical(P)}
    out=[P]
    count=0
    for G in cubic():
        count+=1
        if min(map(int.bit_count,cuts(G)))<3:
            continue
        code=canonical(G)
        if code not in seen:
            seen.add(code)
            out.append(list(code))
    assert count==639 and len(out)==14
    # Tie the enumerated list directly to the input of the second certificate.
    src=Path(__file__).with_name("loads.cpp").read_text(encoding="utf-8")
    block=src.split("const Graph cores[14]={")[1].split("};")[0]
    data=[(int(x),int(y)) for x,y in re.findall(r"\{(\d+),(\d+)\}",block)]
    assert data==[e for G in out for e in G]
    assert "const Vec masks={"+",".join(map(str,X))+"};" in src
    assert "constexpr int small[]={"+",".join(map(str,small))+"};" in src
    return out

def automorphisms():
    # Petersen vertices are the two-subsets of five letters, adjacent when disjoint.
    labels=[(0,1),(2,3),(0,4),(1,2),(3,4),(2,4),(1,4),(1,3),(0,3),(0,2)]
    edge={frozenset(e):i for i,e in enumerate(P)}
    out=[]
    for p in permutations(range(5)):
        vs=[labels.index(tuple(sorted((p[i],p[j])))) for i,j in labels]
        phi=tuple(edge[frozenset((vs[u],vs[v]))] for u,v in P)
        assert set(phi)==set(range(15))
        out.append(phi)
    assert {phi[0] for phi in out}==set(range(15))
    return out

def bits(M):
    return [i for i in range(15) if M>>i&1]
def mask(I):
    return sum(1<<i for i in I)

def deletions(G):
    # connected[D] is 1 iff no nonempty proper cut is contained in D.
    connected=bytearray([1])*N
    C=cuts(G)
    assert min(map(int.bit_count,C))>=3
    for c in C:
        if c.bit_count()>6:
            continue
        free=(N-1)^c
        sub=free
        while True:
            connected[c|sub]=0
            if not sub:
                break
            sub=(sub-1)&free
    return {k:[M for M in range(N) if M.bit_count()==k and connected[M]] for k in range(3,7)}

def tangent_witness(D,k):
    # Search is a heuristic, but stopping requires an exact tangent certificate.
    z=[100000]*15
    L=limit[k]
    terms=[bits(x) for x in D[k]]
    for it in range(151):
        g=[0]*15
        total=0
        for I in terms:
            u=[1]
            for i in I: u.append(u[-1]*z[i])
            total+=u[-1]
            v=1
            for j in range(k-1,-1,-1):
                g[I[j]]+=u[j]*v
                v*=z[I[j]]
        assert total>0
        if (15*max(g))**k*L.denominator<=L.numerator*k**k*total**(k-1):
            return it
        a=max(range(15),key=g.__getitem__)
        b=min((i for i in range(15) if z[i]>0),key=g.__getitem__)
        assert g[a]>g[b]
        A=g[a]-g[b]
        B=sum(prod(z[i]for i in I if i!=a and i!=b)for I in terms if a in I and b in I)
        d=min(z[b],(A+B)//(2*B)) if B else z[b]
        assert d>0
        z[a]+=d
        z[b]-=d
    raise AssertionError("Tangent not found")

def poly(D,k,M,base):
    # Ascending coefficients of F_k((base+t)*1+chi(M)).
    hist=[0]*(k+1)
    for C in D[k]:
        hist[(C&M).bit_count()]+=1
    ans=[0]*(k+1)
    for j,count in enumerate(hist):
        for u in range(j+1):
            for v in range(k-j+1):
                ans[u+v]+=count*comb(j,u)*comb(k-j,v)*(base+1)**(j-u)*base**(k-j-v)
    return tuple(ans)

def star_check(D):
    # Upper bound e3 at total mass 1, one triple of mass 1/2.
    heavy=F(1,6)*(1-3*(F(3,6**2)+F(12,24**2))+2*(F(3,6**3)+F(12,24**3)))
    assert len(D[3])==comb(15,3)-10
    for r,M in enumerate(X):
        assert M.bit_count()==r
        loads=[sum(M>>i&1 for i,e in enumerate(P)if v in e) for v in range(10)]
        assert max(loads)-min(loads)<=1
        for h,t in enumerate(poly(D,3,M,1)):
            assert t>heavy*comb(3,h)*(15+r)**(3-h)*15**h
        for k,q in threshold.items():
            for h,t in enumerate(poly(D,k,M,q)):
                assert t>limit[k]*comb(k,h)*(q+F(r,15))**(k-h)

def raw_bound(D):
    for k,last in ((3,14),(4,12),(5,10),(6,9)):
        for m in range(6,last+1):
            assert comb(m,k)-comb(m-2,k-2)<=poly(D,k,small[m-6],0)[0]

def contracted_graph(G,M):
    component=list(range(10))
    for i,(u,v)in enumerate(G):
        if not (M>>i&1):
            s,t=component[u],component[v]
            assert s!=t
            component=[s if j==t else j for j in component]
    vertices=sorted(set(component))
    n=len(vertices)
    assert n==M.bit_count()-5
    A=[[0]*n for _ in range(n)]
    for i in bits(M):
        u,v=G[i]
        a=vertices.index(component[u]); b=vertices.index(component[v])
        A[a][b]+=1
        if a!=b: A[b][a]+=1
    return A

def isomorphic(A,B):
    n=len(A)
    def visit(p):
        i=len(p)
        if i==n:
            return True
        for j in range(n):
            if j in p or A[i][i]!=B[j][j] or sorted(A[i])!=sorted(B[j]):
                continue
            if all(A[i][h]==B[j][p[h]] for h in range(i)) and visit(p+[j]):
                return True
        return False
    return visit([])

def zeta(masks):
    f=[0]*N
    for C in masks: f[C]=1
    for i in range(15):
        d=1<<i
        for M in range(N):
            if M&d: f[M]+=f[M-d]
    return f

def small_check(G,D,targets):
    coeff=[zeta(D[k])for k in range(3,7)]
    ties=total=0
    for M in range(N-1):
        m=M.bit_count()
        if m<6 or coeff[-1][M]==0:
            continue
        total+=1
        score=tuple(B[M] for B in coeff)
        for S,H in targets[m]:
            if all(a<=b for a,b in zip(score,S)):
                if score==S:
                    ties+=1
                    assert isomorphic(contracted_graph(G,M),H)
                break
        else:
            raise AssertionError("Dominance failed for a contraction")
    return total,ties

def small_targets(D):
    ans={}
    for m,M in enumerate(small,6):
        ans[m]=[]
        for x in ([M,2047] if m==11 else [M]):
            assert x.bit_count()==m
            S=tuple(poly(D,k,x,0)[0] for k in range(3,7))
            H=contracted_graph(P,x)
            assert S[-1]>0
            if m>=10:
                assert all(H[i][i]==0 and max(H[i])<=1 for i in range(len(H)))
            ans[m].append((S,H))
    assert ans[11][0][0]==(163,310,370,224)
    assert ans[11][1][0]==(163,309,368,225)
    return ans

def orbit_check(D):
    # The owner of each marked set is its smallest known permuted mask.
    perms=automorphisms()
    owner={}
    for M in range(N):
        if M in owner: continue
        for perm in perms:
            T=mask(perm[i] for i in bits(M))
            assert T not in owner or owner[T]==M
            owner[T]=M
    assert len(owner)==N and len(set(owner.values()))==396
    representatives=sorted(set(owner.values())-{N-1})
    for q in (1,2):
        coef={M:[poly(D,k,M,q) for k in range(3,7)] for M in representatives}
        def beats(U,V):
            return all(a>=b for c,d in zip(coef[U],coef[V])
                       for a,b in zip(c,d)) and any(c[0]>d[0] for c,d in zip(coef[U],coef[V]))
        # At q=1 the constant terms alone suffice. The stronger condition
        # for discarded masks is also convenient here.
        for M in representatives:
            r=M.bit_count()
            best=[X[r]]
            if r in (6,9) or (q==1 and r in (5,7)):
                best.append(Y[r])
            if M not in best:
                assert any(beats(T,M) for T in best)
        for r,M in Y.items():
            assert M.bit_count()==r and owner[M]==M and owner[X[r]]==X[r]
            A=coef[X[r]]; B=coef[M]
            if q==2 and r in (5,7):
                assert beats(X[r],M)
            else:
                for k in range(4):
                    sign=1 if k<3 else -1
                    diff=[sign*(a-b) for a,b in zip(A[k],B[k])]
                    assert diff[0]>0 and (q==1 or min(diff)>=0)

def upper_sqrt(y):
    u,d=y.numerator*1000**2,y.denominator
    a=isqrt(u//d)
    return F(a+(a*a*d<u),1000)

def extensions(terms):
    # f[I] counts monomials containing I.
    f=[0]*N
    for C in terms: f[C]=1
    for i in range(15):
        d=1<<i
        for M in range(N):
            if M&d: f[M-d]+=f[M]
    return f

def projected_bound(f,k,h):
    # Frobenius norm after projecting away the all-ones direction.
    # Pairing projected tensors is evaluated by intersection sizes.
    total=F(0)
    for j in range(h+1):
        c=sum(v*v for I,v in enumerate(f) if I.bit_count()==j)
        total+=F(factorial(h-j),(-15)**(h-j))*comb(k-j,h-j)**2*c
    return upper_sqrt(total/factorial(h))

def cubic_bound(f):
    # 15^3 times the original tensor multiplied by 3!, after projection.
    T=[0]*(15**3)
    for i,j,k in permutations(range(15),3):
        T[225*i+15*j+k]=f[mask((i,j,k))]
    for d in (1,15,225):
        for b in range(0,len(T),d*15):
            for t in range(b,b+d):
                I=range(t,t+15*d,d)
                s=sum(T[i]for i in I)
                for i in I:T[i]=15*T[i]-s
    rows=[T[i:i+225]for i in range(0,len(T),225)]
    m=max(sum(abs(sum(a*b for a,b in zip(A,B)))for B in rows)for A in rows)
    return upper_sqrt(F(m,(6*15**3)**2))

def lower_test(f,L):
    def entry(i,j):
        return -2*L if i==j else -f[(1<<i)|(1<<j)]
    # Basis vectors e_i-e_14. Exact Schur complements.
    B=[[entry(i,j)-entry(i,14)-entry(j,14)+entry(14,14)
        for j in range(14)] for i in range(14)]
    while B:
        p=B[0][0]
        assert p>0
        B=[[B[i][j]-B[i][0]*B[0][j]/p for j in range(1,len(B))]
           for i in range(1,len(B))]

def local_test(D,k):
    f=extensions(D[k])
    L={4:F(2699,100),5:F(7299,100),6:F(9999,100)}[k]
    lower_test(f,L)
    bounds={3:cubic_bound(f)}
    for h in range(4,k+1):
        bounds[h]=projected_bound(f,k,h)
    margins=[]
    for r,M in enumerate(X):
        a=core_threshold[k]+F(r,15)
        K=2+F(r*(15-r),15)
        # Displacement chi(M)-r/15. Evaluate at unit center, retaining
        # the degree in the displacement via a separate variable.
        t=poly(D,k,M,-F(r,15))
        # t[j] is the coefficient of y^j in F_k(d+y*1).
        assert t[k-1]==0
        margin=t[k-2]+L*K
        for h,B in bounds.items():
            term=t[k-h]-B*upper_sqrt(K**h)
            assert term<=0
            margin+=term/a**(h-2)
        assert margin>0,(k,r,M,margin)
        margins.append(margin)
    print(f"Degree {k} tensor comparison: L={L}, upper bounds={list(map(str,bounds.values()))}, "
          f"margin >= {int(min(margins)*1000)}/1000")

def main():
    graphs=enumerate_cores()
    terms=deletions(P)
    assert [len(terms[k]) for k in range(3,7)]==[445,1230,2172,2000]
    star_check(terms)
    raw_bound(terms)
    orbit_check(terms)
    print("Core enumeration, stars, raw and balanced-mask inequalities passed.")
    target=small_targets(terms)
    total=ties=longest=0
    for i,G in enumerate(graphs):
        D=deletions(G)
        a,b=small_check(G,D,target)
        total+=a
        ties+=b
        if i:
            for k in range(4,7):
                longest=max(longest,tangent_witness(D,k))
    print(f"Checked {total} contractions, {ties} endpoint ties, 39 tangent bounds, "
          f"at most {longest} exchanges.")
    for k in (4,5,6):
        local_test(terms,k)
    print("All comparisons passed.")

if __name__=="__main__":
    main()

