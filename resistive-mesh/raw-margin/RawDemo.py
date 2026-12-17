"""Synthetic exercise of Raw.locate; this is a regression test, not a proof.
Run OPENBLAS_NUM_THREADS=1 python3 -B RawDemo.py next to Raw.py and Cuts.json.
"""
import numpy as np
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import splu
from Raw import n,wall,locate,certify,N,E

def examples():
    grid = np.arange(n*n).reshape(n,n)
    left = np.r_[grid[:,:-1].ravel(),grid[:-1,:].ravel()]
    right = np.r_[grid[:,1:].ravel(),grid[1:,:].ravel()]
    I = np.arange(E)
    v = np.ones(E)
    b = coo_matrix((np.r_[-v,v],(np.r_[left,right],np.r_[I,I])),
                   shape=(n*n,E)).tocsc()[:-1]
    rng = np.random.default_rng(661)
    r = 1+0.01*(2*rng.integers(2,size=E)-1)
    a = splu((b@diags(1/r)@b.T).tocsc())
    base = np.r_[a.solve(b@v/62),0]
    drops = base[right]-base[left]
    colors = np.vstack((a.solve(b.toarray()),np.zeros(E)))
    rho = colors[right,I]-colors[left,I]

    def noisy(v):
        # ±189 nV plus rounding <= 0.5 nV, new offset every time.
        offset = rng.integers(-10**8,10**8)
        noise = 189*(2*rng.integers(2,size=len(wall))-1)
        return np.rint(v[wall]*1e8).astype(np.int64)+noise+offset

    x = noisy(base)
    yield None,x,noisy(base*.99)
    for i in range(E):
        f = 1 if i%3==0 else .5
        g = .99 if i%2==0 else 1.01
        y = base+(drops[i]/(r[i]/f-rho[i]))*colors[:,i]
        yield i,x,noisy(g*y)

if __name__=="__main__":
    cache = certify()
    count = 0
    for label,x,y in examples():
        assert locate(x,y,cache)==label,label
        count += 1
    print("Synthetic tests passed:",count)
