"""Directed-arithmetic four-check certificate for the synthetic 5--10 MW policy.
The other solver/report uses geometric arcs; this certificate instead bounds
the affine rotated branch identity of the paper with explicit series losses.
Uses mpmath's interval arithmetic. Run: python3 policy_certificate.py
"""
if not __debug__:
    raise SystemExit("Run this certificate without Python -O; checks must remain enabled.")
from mpmath import iv
iv.dps=40
def I(v): return iv.mpf(str(v))
def hull(l,h): return iv.mpf([l.a,h.b])
parent=[-1,0,1,2,2,1,5,5]
length=["0","3.4","1.7","1.1","1.4","2.2","1.2","1.6"]
V=list(map(I,["1","1.00284041","1.00437445","1.00470056","1.00479098","1.00483391","1.00518993","1.00531087"]))
n=len(V);zero=I(0);one=I(1);baseI=I("1e7")/(I("66000")*iv.sqrt(3))
r=[zero];x=[zero];sh=[zero];Zbase=I("435.6");omega=100*iv.pi
for i in range(1,n):
    L=I(length[i]);large=i==1
    r.append(L*I(".040" if large else ".128")/Zbase)
    x.append(L*I(".00035" if large else ".000443")*omega/Zbase)
    sh.append(L*I(".000000300" if large else ".000000163")*omega*Zbase)
a=[zero]+[r[i]/x[i] for i in range(1,n)]
d=[zero]+[(r[i]**2+x[i]**2)/(2*x[i]) for i in range(1,n)]
ch=[[k for k in range(1,n) if parent[k]==i] for i in range(n)]
sub=[[i] for i in range(n)]
T=[(zero,zero) for i in V];Jmax=[zero for i in V]
def branch(i,p):
    v,w=V[i],V[parent[i]];Y=1/iv.sqrt(r[i]**2+x[i]**2)
    g=r[i]*Y**2;b=x[i]*Y**2;z=(p-g*v*v)/(v*w*Y)
    assert abs(z)<1
    s=iv.sqrt(1-z*z)
    cd=(b*s-g*z)/Y;sd=(g*s+b*z)/Y
    assert cd>I(".99") and abs(sd)<I(".01")
    assert b*cd>abs(g*sd) # positive both directional power derivatives
    t=v*w*(g*cd+b*sd)-g*w*w
    J=Y**2*((v-w)**2+2*v*w*(1-cd))
    return t,J
for i in range(n-1,0,-1):
    j=parent[i];sub[j]+=sub[i]
    ql,jl=branch(i,I(".5")+sum((T[k][0] for k in ch[i]),zero))
    qu,ju=branch(i,I("1")+sum((T[k][1] for k in ch[i]),zero))
    assert ql<qu
    T[i]=(ql,qu)
    jm=max(jl.b,ju.b);Jmax[i]=jm
    # Max |series current| over a small-angle interval is at one of its endpoints.
    # Add the respective terminal charging magnitude by the triangle inequality.
    ia=(iv.sqrt(jm)+max(V[i],V[j])*sh[i]/2)*baseI
    assert ia < I(775 if i==1 else 445)
    print("line",i,"terminal current upper rounded up [A]",int(float(ia.b))+1)
def endpoints(i,delta):
    # Relax clipping: p_i=.5+.5*t+e_i, |e_i|<=.5*delta.
    # For fixed p-errors and current terms, terminal norm is convex in t, so
    # the two endpoints cover all t. Triangle relaxation on error signs follows.
    j=parent[i]; W=[v*v for v in V]
    b0=(W[i]-W[j])/(2*x[i])-sum(((W[k]-W[i])/(2*x[k]) for k in ch[i]),zero)
    b0-=W[i]*(sh[i]+sum((sh[k] for k in ch[i]),zero))/2
    nu=[zero for _ in V];nu[i]=d[i]
    cf=[zero for _ in V];cf[i]=-a[i]
    for k in ch[i]:
        nu[k]+=d[k]
        for e in sub[k]:
            nu[e]-=(a[k]-a[i])*r[e];cf[e]+=a[k]-a[i]
    rho=sum((nu[e]*hull(zero,Jmax[e]) for e in range(1,n)),zero)
    dr=delta/2
    er=sum((abs(cf[e])*dr for e in range(1,n)),zero)
    sup=zero
    for t in (zero,one):
        p0=(one+t)/2
        qm=b0+sum(cf,zero)*p0+rho+hull(-er,er)
        norm=iv.sqrt((p0+dr)**2+abs(qm).b**2)*10
        sup=max(sup,norm.b)
    return sup
if __name__=="__main__":
    for i in range(1,n):
        s=endpoints(i,I(".05"))
        print("node",i,"terminal MVA upper",s)
        assert s<I("12.5")
    # At the high own-power endpoint with independently variable 5--10 MW on
    # each child subtree the published certificate has D'=D/2 and same global E.
    # Round D down and E up using certified enclosing decimals from that script.
    lower=10*iv.sqrt(1+(I("1.66781652070758")/2-I(".03735606617258"))**2)
    assert lower>I("12.78")
    print("independent generation: ANY static plan requires >=",lower,"MVA at node 1")
