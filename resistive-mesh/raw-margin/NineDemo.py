"""Pure Python synthetic test; optionally compare a locally built NineC.so.
See the README. These tests are NOT the proof of the tolerance guarantee.
"""
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import splu
import Nine

n,N,E,wall = 32,992,1984,Nine.wall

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
        # ±149 nV plus rounding <= 0.5 nV, new offset every time.
        offset = rng.integers(-10**8,10**8)
        noise = 149*(2*rng.integers(2,size=len(wall))-1)
        return np.rint(v[wall]*1e8).astype(np.int64)+noise+offset

    x = noisy(base)
    yield None,x,noisy(base*.99)
    for i in range(E):
        f = 1 if i%3==0 else .5
        g = .99 if i%2==0 else 1.01
        y = base+(drops[i]/(r[i]/f-rho[i]))*colors[:,i]
        yield i,x,noisy(g*y)


def exercise(compare_c):
    image = Nine.layout()
    if compare_c:
        import ctypes as c
        lib = c.CDLL(str(Path(__file__).with_name("NineC.so").resolve()))
        sums = c.c_int64*9
        lib.nine_sample.argtypes = (c.c_char_p,sums,c.c_uint,c.c_int32)
        lib.nine_locate.argtypes = (c.c_char_p,sums,sums)
        assert len(image)==11308

    def scan(x):
        p = Nine.summarize(image,x)
        if compare_c:
            s = sums()
            for i,t in zip(wall,x):
                assert -(1<<31)<=int(t)<(1<<31)
                assert not lib.nine_sample(image,s,i,int(t))
            assert p==tuple(s)
        return p

    def test(x,y):
        a,b = scan(x),scan(y)
        k = Nine.locate(image,a,b)
        if compare_c:
            v = lib.nine_locate(image,sums(*a),sums(*b))
            assert v==(-1 if k is None else k)
        return k

    ct = 0
    for label,x,y in examples():
        assert test(x,y)==label,label
        ct += 1
    print("Synthetic board tests passed:",ct)
    if compare_c:
        # Check agreement on arbitrary int32 data too. Such inputs need
        # not represent a physical grid; no label guarantee is intended.
        rng = np.random.default_rng(315)
        for _ in range(512):
            x,y = (2**32-1)*rng.integers(2,size=(2,124),dtype=np.int64)-2**31
            if scan(x)[0]<=0:
                x = -1-x
            if scan(x)[0]>0:
                test(x,y)
        print("C/Python comparison passed")


if __name__=="__main__":
    import argparse
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--compare-c",action="store_true")
    exercise(parser.parse_args().compare_c)

