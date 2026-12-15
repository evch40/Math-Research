"""Seeded checks of both exceptional open-set constructions."""
import numpy as np

from threshold import OddRatio, TwicePrime, threshold


def verify(example, rng):
    w0, x0 = example.w, example.initial
    assert len(x0) == example.state(w0, x0)[2].size
    assert np.linalg.norm(example.state(w0, x0)[2]) < 1e-11
    eps = 1e-6
    def residual(x):
        return example.state(w0, x)[2]
    J = np.stack([(residual(x0+eps*e)-residual(x0-eps*e))/(2*eps)
                  for e in np.eye(len(x0))], axis=1)
    assert np.linalg.matrix_rank(J) == len(x0)
    smallest = np.linalg.svd(J, compute_uv=False)[-1]
    assert smallest > 1e-6
    def intensities(z):
        return abs(np.fft.fft(z, norm="ortho"))**2
    size = threshold(example.n)+1
    gaps = []
    for scale in [0.,1e-6,1e-5,1e-4]:
        w = w0+scale*(rng.normal(size=len(w0))+1j*rng.normal(size=len(w0)))
        f,g = example.solve(w)
        for signal in (f,g):
            assert np.count_nonzero(abs(signal-1)>1e-10) <= size
            np.testing.assert_allclose(abs(signal),1.,atol=1e-11,rtol=0.)
        assert np.linalg.norm(f-g) > 1.
        gap = np.linalg.norm(intensities(w*f)-intensities(w*g))
        assert gap < 1e-8
        gaps.append(gap)
    print(f"n={len(w0):3d}, allowed defects={size:2d}, rank={len(x0):2d}, "
          f"min singular value={smallest:.3e}, max intensity gap={max(gaps):.3e}")


if __name__ == "__main__":
    expected = {2:0,3:0,4:1,5:1,6:2,8:3,9:3,10:3,12:4,18:6,22:9,25:7,
                27:8,30:8,32:9,49:11,75:16,125:26,343:52}
    for n, value in expected.items():
        assert threshold(n) == value, (n,threshold(n),value)
    rng = np.random.default_rng(4615)
    for p,ell in [(3,3),(5,3),(5,5),(7,3),(7,5),(7,7)]:
        verify(OddRatio(p,ell), rng)
    for q in (5,7,11,13,17,19):
        verify(TwicePrime(q), rng)
