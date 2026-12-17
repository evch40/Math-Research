"""Exact two-axial-scan calculation for the 8 by 8 square.
Python 3.9+; standard library only. Run: python3 Axes.py
All checks use integers or fractions; printed decimal units are illustrative.
The physical margin reported here is half the distance modulo offsets.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Re-run with assertions enabled")

n = 8
m = n*(n-1)
wall = [p for p in range(n*n)
        if p%n in (0,n-1) or p//n in (0,n-1)]
Z = len(wall)
X = [F(2*(p%n)+1-n,2*n) for p in wall]
kappa = F(n-1,n)
limit = F(1,2500)       # 40 microvolts at 100 mV nominal scale
path = Path(__file__).with_name('Axes.json')

def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))

def exact_mesh():
    """Fraction-free inversion; L times the resulting dipoles is rechecked."""
    N=n*n
    arcs=[(j*n+i,j*n+i+1) for j in range(n) for i in range(n-1)]
    arcs += [(i,i+n) for i in range(m)]
    L=[[0]*N for _ in range(N)]
    for i,j in arcs:
        L[i][i]+=1; L[j][j]+=1
        L[i][j]-=1; L[j][i]-=1
    A=[[u+1 for u in row]+[int(i==j) for j in range(N)]
       for i,row in enumerate(L)]
    prev=1
    for j in range(N):
        pivot=A[j][j]
        assert pivot>0
        for i in range(N):
            if i!=j:
                a=A[i][j]
                A[i]=[(pivot*x-a*y)//prev for x,y in zip(A[i],A[j])]
        prev=pivot
    R=[]; U=[]
    for i,j in arcs:
        t=[row[N+j]-row[N+i] for row in A]
        assert all(dot(row,t)==prev*((k==j)-(k==i)) for k,row in enumerate(L))
        R.append([F(t[b]-t[a],prev) for a,b in arcs])
        U.append([F(t[p],prev*n) for p in wall])
    return R,U

def solve(rows):
    """Square equations with one or more exact right-hand sides."""
    a=[list(map(F,r)) for r in rows]
    d=len(a)
    for k in range(d):
        t=next(i for i in range(k,d) if a[i][k])
        a[k],a[t]=a[t],a[k]
        a[k]=[x/a[k][k] for x in a[k]]
        for i in range(d):
            if i!=k and a[i][k]:
                a[i]=[x-a[i][k]*y for x,y in zip(a[i],a[k])]
    return [r[d:] for r in a]

def pack(row):
    """Common denominator for fast exact evaluation."""
    d=lcm(*(r.denominator for r in row))
    return [int(r*d) for r in row],d

def value(k,row):
    nums,d=row
    return F(dot(k,nums),d)

def mixed_classes(R,U):
    # The zeroth class here is INACTIVE on the horizontal drive.
    classes=[[pack([F(0)]*Z)]]
    for i in range(m):
        low=1/(2-R[i][i])
        assert low>0
        rows=[[low*x for x in U[i]]]
        for j in range(m,2*m):
            assert R[j][j]<1
            c=R[i][j]/(1-R[j][j])
            rows.append([low*(x+c*y) for x,y in zip(U[i],U[j])])
        classes.append([pack(row) for row in rows])
    return classes

def labels():
    return [()]+[(i,) for i in range(m)]+list(combinations(range(m),2))

def parallel_classes(R,U):
    classes=[]
    for edges in labels():
        rows=[]
        for q in product((1,2), repeat=len(edges)):
            a=solve([[(q[j] if j==k else 0)-R[e][f] for k,f in enumerate(edges)]+[1]
                     for j,e in enumerate(edges)])
            w=[r[0] for r in a]
            assert all(x>0 for x in w)
            y=[x+sum(b*U[e][p] for b,e in zip(w,edges)) for p,x in enumerate(X)]
            assert energy(y)==kappa+F(sum(w),n**2)
            rows.append(y)
        classes.append(rows)
    return classes

def energy(row):
    return sum(x*((p%n==n-1)-(p%n==0)) for x,p in zip(row,wall))*F(1,n)

def screen(classes):
    # Outward rounded bounds for all electrode contrasts divided by energy.
    scale=10**8
    feat=[]
    for rows in classes:
        box=[]
        for row in rows:
            a=energy(row)
            assert a>=kappa
            box.append([int(x*scale//a) for x in row])
        feat.append(box)
    count=len(classes)
    allbits=(1<<count)-1
    keep=[allbits]*count
    for p,q in combinations(range(Z),2):
        low=[];high=[]
        for box in feat:
            t=[row[p]-row[q] for row in box]
            low.append(min(t)-1)
            high.append(max(t)+1)
        bnd=(scale+max(max(high),-min(low)))*4*limit/kappa
        cut=bnd.numerator//bnd.denominator
        order=sorted(range(count),key=low.__getitem__)
        a=0;mask=0
        for j in sorted(range(count),key=high.__getitem__):
            while a<count and low[order[a]]<=high[j]+cut:
                mask |= 1<<order[a]
                a+=1
            keep[j] &= mask
    for i,bits in enumerate(keep):
        bits &= (1<<i)-1
        while bits:
            j=(bits&-bits).bit_length()-1
            bits ^= 1<<j
            if (keep[j]>>i)&1:
                yield i,j

def reflect(edges,s,t):
    return tuple(sorted(((n-1-j) if t else j)*(n-1)+((n-2-i) if s else i)
                        for j,i in map(lambda e:divmod(e,n-1),edges)))

def canonical(pairs,words):
    maps=[{reflect(w,s,t):i for i,w in enumerate(words)} for s,t in product((0,1),repeat=2)]
    return sorted({min(tuple(sorted((a[words[i]],a[words[j]]),reverse=True))
                       for a in maps) for i,j in pairs})

def verify_row(certificate,A,B,mixed):
    k=[0]*Z
    for index,coefficient in certificate:
        assert type(index)==type(coefficient)==int and 0<=index<Z
        k[index]+=coefficient
    size=sum(map(abs,k))
    assert size>0 and not sum(k)
    if mixed:
        assert not dot(k,X)
    a=min(value(k,t) for t in A)
    b=-max(value(k,t) for t in B)
    assert min(a,b)>=0 and a+b>2*limit*size

def pointwise(w,t):
    return w[0]+w[1]*t

def piece(vertices,pair,basis):
    # In the order S then T: selected corners; gain flags (1=lower,
    # -1=upper, 0=interior); signed one-based extremal electrode list.
    selected,flags,edges=basis
    assert len(selected)==len(flags)==2 and set(flags)<=set((-1,0,1))
    assert all(type(i)==int and i and abs(i)<=Z for i in edges)
    loc=[abs(i)-1 for i in edges]
    assert len(set(loc))==len(loc)
    signs=[1 if i>0 else -1 for i in edges]
    rows=[vertices[i] for i in pair]
    used=[]
    for j,K in enumerate(selected):
        assert K and len(K)==len(set(K))
        for i in K:
            assert type(i)==int and 0<=i<len(rows[j])
            used.append((j,[(1-2*j)*x for x in rows[j][i]]))
    L=len(used);d=len(loc)
    assert d+sum(map(abs,flags))==L+2
    # Primal: x on corners, free constant shift, and sup deviation.
    eq=[[v[p] for j,v in used]+[1,-s,0,0] for p,s in zip(loc,signs)]
    for j,flag in enumerate(flags):
        if flag:
            eq.append([int(z==j) for z,v in used]+[0,0,1,int(flag<0)])
    sol=solve(eq)
    # Collect all affine inequalities c0+c1*delta>=0.
    lhs=sol[:L]+[sol[-1]]
    for j in (0,1):
        g,h=[sum(sol[k][l] for k,(z,v) in enumerate(used) if z==j) for l in (0,1)]
        lhs.extend([[g-1,h],[1-g,1-h]])
    for p in range(Z):
        e=[sol[-2][l]+sum(sol[k][l]*v[p] for k,(z,v) in enumerate(used)) for l in (0,1)]
        for s in (-1,1):
            lhs.append([sol[-1][l]+s*e[l] for l in (0,1)])
    lo=F(0);hi=None
    for a,b in lhs:
        if b>0:lo=max(lo,-a/b)
        elif b<0:hi=-a/b if hi is None else min(hi,-a/b)
        else:assert a>=0
    assert hi is None or hi>=lo
    # Dual: k on signed extremal electrodes; a,b signed lower bounds.
    eq=[[1]*d+[0,0,0], signs+[0,0,1]]
    eq.extend([[v[p] for p in loc]+[j-1,-j,0] for j,v in used])
    for j,flag in enumerate(flags):
        if not flag:
            eq.append([0]*d+[1-j,j,0])
    w=[r[0] for r in solve(eq)]
    k=[0]*Z
    for p,z in zip(loc,w[:d]):
        k[p]=z
    assert not sum(k) and sum(map(abs,k))==1
    a=min(dot(k,v) for v in rows[0])
    b=-max(dot(k,v) for v in rows[1])
    assert sol[-1]==[a+b,min(a,0)+min(b,0)]
    return lo,hi,tuple(u/2 for u in sol[-1])

def curve(vertices,exceptions):
    # Validate each individual curve, then its lower envelope.
    tracks={}
    critical={F(0)}
    for i,j,bases in exceptions:
        pieces=sorted((piece(vertices,(i,j),b) for b in bases),key=lambda r:r[0])
        stop=F(0)
        for lo,hi,line in pieces:
            assert stop is not None and lo<=stop
            critical.add(lo)
            if hi is not None: critical.add(hi)
            stop=None if hi is None else max(stop,hi)
        assert stop is None
        tracks[i,j]=pieces
    lines={row[2] for p in tracks.values() for row in p}
    for (a,b),(c,d) in combinations(lines,2):
        if b!=d and (a-c)/(d-b)>0:
            critical.add((a-c)/(d-b))
    seq=sorted(critical)
    answer=[]
    for p,q in zip(seq,seq[1:]+[None]):
        t=p+1 if q is None else (p+q)/2
        choices=[]
        for pair,pp in tracks.items():
            options=[line for lo,hi,line in pp if lo<=t and (hi is None or hi>=t)]
            assert options
            choices.append((pointwise(options[0],t),pair,options[0]))
        y,pair,line=min(choices)
        assert y>0 and pointwise(line,p)<limit and line[1]<=0
        assert q is not None or line[1]==0
        if not answer or answer[-1][1:]!=(pair,line):
            answer.append((p,pair,line))
    return answer

def main():
    R,U=exact_mesh()
    mixed=mixed_classes(R,U)
    vertices=parallel_classes(R,U)
    words=labels()
    pairs=list(screen(vertices))
    active=canonical(pairs,words)
    data=json.loads(path.read_text())
    exceptions={(i,j) for i,j,B in data['exceptions']}
    assert exceptions and exceptions.issubset(set(active))
    testmixed=canonical(((i,j) for i in range(m+1) for j in range(i)),words[:m+1])
    testparallel=[p for p in active if p not in exceptions]
    print('parallel labels, pairs, screened survivors, representatives:',
          len(words),len(words)*(len(words)-1)//2,len(pairs),len(active))
    print('dual checks (mixed and parallel):',len(testmixed),len(testparallel))
    packs=[[pack(r) for r in rows] for rows in vertices]
    for name,pairs,classes in [('mixed',testmixed,mixed),('parallel',testparallel,packs)]:
        records=data[name]
        assert len(records)==len(pairs)
        for k,(i,j) in zip(records,pairs):
            verify_row(k,classes[i],classes[j],name=='mixed')
    env=curve(vertices,data['exceptions'])
    print('Exact optimal noise-radius pieces: delta start; supports; intercept; slope')
    for p,(i,j),(a,b) in env:
        print(p,words[i],words[j],a,b)
    print('Decimal summary for nominal scale 100 mV and unit minimum gain:')
    for p,(i,j),(a,b) in env:
        print(f'{float(p):.12g}: {float(a)*1e5:.10f} {float(b)*1e5:+.10f} delta (uV)')
    print('PASS')
if __name__=='__main__':
    main()
