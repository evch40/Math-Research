# Intersecting distance spheres in discrete fillings of a cycle

**Evyavan Choudhary**  
Georgia Institute of Technology

[Paper (PDF)](Spheres.pdf) · [LaTeX](Spheres.tex)

## Question and result

Let a finite simplicial complex be made of triangles, with each edge in either one or two triangles. The edges in only one triangle form its boundary. Suppose the boundary is a cycle of length $n$, and allowing paths through the complex never shortens the distance between two boundary vertices. How few vertices can the complex have?

Every such filling has **at least $55n^2/432$ vertices**. Orientability, genus bounds and a manifold hypothesis are unnecessary. The same leading coefficient holds if boundary distances are preserved up to a factor tending to one.

[Briggs and Wells, Question 1.3 and Theorem 2.1](https://arxiv.org/pdf/2602.17859#page=2) give the coefficient $1/8$. The new lower bound is larger by a factor $55/54$. With [He’s upper construction](https://arxiv.org/abs/2605.08909), the asymptotic density lies in the interval

$$
\frac{55}{432}\le D^*\le\frac16.
$$

This is a vertex bound in the discrete problem. It neither determines the exact constant nor settles Gromov’s filling area conjecture.

## Proof idea

Each distance sphere about a boundary point contains a path between two boundary vertices. Counting their lengths separately gives the basic bound. Take an interior vertex of one such path and change the centre to one of its endpoints. In the new sphere the vertex must either miss the chosen path or occupy a place close to its end. The number of such places is controlled by the total excess length. A monotone choice of endpoint keeps different requests from using the same place. A triangulated collar relates exact and approximate preservation of distance.

The proof is on paper and has been independently checked within this project. No external peer review is implied.

ChatGPT 6.3 Astra was used in the development of this research.
