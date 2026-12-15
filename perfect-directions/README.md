# Exact coincidence sets of quadrature laws with prescribed packing dimension

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](PerfectDirections.pdf) · [LaTeX source](PerfectDirections.tex) · [Lean: signed projection theorem](Lean/)

Two orthogonal pure states can have exactly the same measurement distributions on a perfect set of homodyne angles of packing dimension one, and different distributions at every other angle. More generally, every nonempty compact perfect set $K$ of directions contains such an exact coincidence set $Z$ with $\dim_{\mathrm P} Z=\dim_{\mathrm P} K$. One can prescribe any finite subset of $K$ that must belong to $Z$. The two states are reflections of one another.

## The result and its scope

A quadrature at angle $\theta$ is the observable $Q\cos\theta+P\sin\theta$, where $Q$ is position and $P$ is momentum. Directions are counted modulo $\pi$. [Fang and Hou](https://arxiv.org/abs/2612.01046) prove nonuniqueness for every finite family, while a countable dense set determines all pure states up to constant phase. The paper constructs a single pair for which the **entire** set of indistinguishable directions is uncountable, compact, has no isolated points, and can lie in an arbitrarily short arc.

The constructed sets have Hausdorff dimension zero. Full packing dimension does not mean positive angular measure. The result neither asserts agreement on every prescribed infinite set nor imposes a regularity or energy bound on the wave functions. The [finite-family Schwartz theorem](../finite-energy-pauli/) concerns a different question.

## Proof

The proof uses Fang and Hou’s individual-defect bound, [Theorem 4.1, equation (4.1)](https://arxiv.org/pdf/2612.01046#page=7). A collection of displaced Gaussians excludes unwanted angles by separating the two extreme projected corners of a signed cube. A local smooth approximation makes the error flat to all orders at one angle. Moving that angle permits the simultaneous insertion of sufficiently many nearby directions to retain the packing dimension of the host. The exclusion step ensures that no additional directions appear in the limit.

The paper also gives a category theorem for finite angular prescriptions and an exact coincidence result for position densities under free Schrödinger evolution. The analytic proof is given in the paper. The [Lean supplement](Lean/) verifies the finite sign pairing, extreme-corner gap, and reflection-symmetry criterion used by the exclusion argument. Compile the self-contained source with pdfLaTeX twice to resolve the references.

## Acknowledgment

ChatGPT 6.3 Astra was used in the development of this research.
