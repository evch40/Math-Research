# Exact integer certificate for a one-turn strand, Python 3.
# (a,b) represents a+ib. The Newton steps generate hints only.
if not __debug__:
    raise RuntimeError("Run Python without -O to enable the checks.")
N=4096
M=10**7

def add(*zs):
    return sum(z[0] for z in zs), sum(z[1] for z in zs)

def scale(a,z):
    return a*z[0], a*z[1]

def mul(z,w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]

def height(z):
    return abs(z[0])+abs(z[1])

def distance(z,w):
    return height(add(z,scale(-1,w)))

initial=[(2163,88),(-2181,255),(611,-282),(-593,-61)]
roots=[scale(M//1000,z) for z in initial]
for k in range(4*N+1):
    p,j=divmod(k,N)
    H=N*N+j*j
    z=mul([(1,0),(0,1),(-1,0),(0,-1)][p%4],
          ((N*N-j*j)*M//H, 2*N*j*M//H))
    z2=mul(z,z)
    a=add(mul((-8,2),z2),(-12*M*M,0))
    b=mul((0,-6),mul(z2,z))
    c=add(mul((0,-2),mul(z2,z2)),mul((4*M*M,-M*M),z2),(3*M**4,0))
    def FD(w):
        t=mul(w,w)
        return (add(mul(add(scale(4,t),a),t),mul(b,w),c),
                add(mul(add(scale(16,t),scale(2,a)),w),b))
    for i,w in enumerate(roots):
        old=w
        for _ in range(2):
            F,D=FD(w)
            R=mul(F,(D[0],-D[1]))
            s=D[0]**2+D[1]**2
            w=add(w,(-R[0]//s,-R[1]//s))
        F,D=FD(w)
        assert 2500*height(F)<M**4
        assert 5*max(map(abs,D))>7*M*(height(w)**2+M*M)
        assert 50*distance(w,old)<M
        roots[i]=w
    assert 32*roots[0][1]>M
    assert all(5*distance(w,v)>M for i,w in enumerate(roots) for v in roots[:i])
    if k==0:
        starts=roots[:]
assert all(50*distance(roots[i],starts[i^1])<M for i in range(4))
print('certified',starts,roots)

