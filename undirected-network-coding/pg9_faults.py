"""Exact single-use GF(9) substitution census. Run next to pg9_checker.py."""
from itertools import product
import numpy as np
import pg9_checker as p

def census(baseline=False):
    B,C,J=p.layout(baseline)
    bi={e:i for i,e in enumerate(B)}
    wires=sorted(set(range(len(p.E)))-set(B)-C-J)
    wi={e:i for i,e in enumerate(wires)}
    n=len(B); w=len(wires); U=np.eye(n+w,dtype=np.uint8)
    sent={}; recovered={}
    for v in p.P:
        es=p.inc[v]; pts=[p.T[p.ot(e,v)%91] for e in es]
        coord={tuple(p.ad(p.mu(s,x),p.mu(t,y)) for x,y in zip(*pts[:2])):(s,t)
               for s,t in product(p.K,repeat=2)}
        m=[]
        for pt in pts:
            s,t=coord[pt]
            if v>=91:s,t=p.pw(s,3),p.pw(t,3)
            m.append([p.mu(p.pw(s,4-j),p.pw(t,j)) for j in range(5)])
        rows=[i for i,e in enumerate(es) if e in C or
              (e in bi and v==p.o(e)[0]) or (e in wi and v==p.o(e)[1])]
        outs=[i for i,e in enumerate(es) if
              (e in bi and v==p.o(e)[1]) or (e in wi and v==p.o(e)[0])]
        zero=np.zeros(n+w,dtype=np.uint8)
        vals=np.array([zero if es[i] in C else U[bi[es[i]]] if es[i] in bi
                       else sent[es[i]] for i in rows])
        q=np.array([m[i] for i in outs],dtype=np.uint8).reshape((-1,5))
        coef=p.prod(q,p.invert([m[i] for i in rows]))
        out=p.prod(coef,vals)
        for i,row in zip(outs,out):
            e=es[i]
            if e in bi:recovered[e]=row
            else:
                assert row[n+wi[e]]==0
                row[n+wi[e]]=1
                sent[e]=row
    Y=np.array([recovered[e] for e in B])
    assert np.array_equal(Y[:,:n],U[:n,:n])
    h=Y[:,n:].T!=0
    g=np.array([sent[e][:n] for e in wires])!=0
    b=h.sum(axis=1)
    result=(n,w,int(b.min()),float(np.median(b)),int(b.max()),int(b.sum()),
            int((b>=50).sum()),int(g.sum()),int((g&h).sum()))
    return result

if __name__=="__main__":
    print("sessions,sends,min,median,max,total,at_least_50,forward,joint")
    print(census(True)); result=census(False); print(result)
    assert result==(158,736,3,133,149,79648,639,79611,50396)
