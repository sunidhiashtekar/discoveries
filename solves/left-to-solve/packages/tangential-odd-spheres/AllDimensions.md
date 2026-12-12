# A tangential fixed-point embedding of every odd sphere

**Claim.** For each positive odd integer d there is a smooth embedding of Sᵈ in ℝ³ᵈ such that every continuous self-map of Sᵈ has a point where the tangent planes of the embedding at the point and its image are parallel. This gives a written answer to [Ali Taghavi's question](https://mathoverflow.net/questions/220619/a-tangential-fixed-point-property-for-manifolds-embedded-in-euclidean-spaces). The [complete theorem](port/verification.json) checks locally on the project’s pinned Lean version. The single-file submission and upstream credit are pending.

## Two maps with different degrees

Write the unit sphere as the pairs (v,s) in ℝᵈ × ℝ with ‖v‖²+s²=1. Let R(v,s)=(−v,s). Its degree is −1 because its ambient orthogonal matrix has determinant (−1)ᵈ. The identity has degree +1. [Degree of an orthogonal map on the sphere](https://ncatlab.org/nlab/files/KobinAT2016.pdf#page=73)

For every continuous f from the sphere to itself, either f(x)=x for some x or f(x)=R(x) for some x. Indeed, given two sphere maps f and g without a coincidence, the straight segment from f(x) to −g(x) avoids zero at every x. Otherwise both endpoints have norm one and must be antipodal, giving f(x)=g(x). Normalizing that segment gives a homotopy from f to −g. If f avoids both the identity and R, their negatives are homotopic. Composing with the antipodal map then makes the identity homotopic to R, contrary to their degrees.

Thus it suffices to construct an embedded sphere whose tangent-direction planes agree at every pair x and R(x).

## The embedding

Fix L=1/3 and U=2/3. Write r(s)=√(1−s²). Fix a unit vector j in ℝᵈ. Define θ(t)=exp(−1/t) for positive t and zero otherwise. This is smooth and positive exactly on t>0. Set

    a(s) = θ(L−s),       b(s) = θ(s−U).

In particular a is strictly decreasing below L and a′(0)≠0. Take a smooth nondecreasing function ψ which is zero on s≤L and one on s≥U. For instance take ψ(s)=θ(s−L)/(θ(s−L)+θ(U−s)). The denominator is positive everywhere. Choose ε>0 so that ε<r(U)/3 and ε max|ψ′|<L/2. The maximum exists since ψ′ is continuous and supported on [L,U]. Put χ=εψ and define

    E(v,s) = (v + χ(s)j,  a(s)v,  b(s)v)    in ℝᵈ × ℝᵈ × ℝᵈ.

This is the restriction of a smooth ambient map.

## Injectivity

For a nonpole below L, only the second of the last two blocks is nonzero. For a nonpole above U, only the third is nonzero. On the collar L≤s≤U and at the poles, both blocks vanish.

Below L the first block gives v. If v≠0, the second block then gives a(s), which determines s by strict monotonicity. Above U the first block gives v after subtracting εj. Since s>0, its norm determines s.

In the first coordinate plane, a collar latitude s is a sphere of radius r(s) about χ(s)j. For L≤s<t≤U, the radius decreases by at least L(t−s) because −r′(u)=u/r(u)≥L. The center moves by at most L(t−s)/2. Thus the smaller closed ball is strictly inside the larger, and the two boundary spheres are disjoint. At fixed s the first block recovers v. Every collar point has first-block norm at least r(U)−ε>2ε, whereas the two pole images are 0 and εj. They are distinct. This exhausts all possible collisions.

## Tangent spaces

Write tangent vectors to the domain as (w,t) with ⟨v,w⟩+st=0. Off the collar, the first derivative block is w. If the differential kills (w,t), then w=0 and st=0. For s≠0 this forces t=0. At s=0 one has ‖v‖=1, and the second block of the differential becomes a′(0)t v, which also forces t=0. This argument includes both poles.

On the closed collar the last two derivative blocks vanish, including at the endpoints by smoothness. The first derivative block is w+χ′(s)t j. If this is zero, the tangent constraint gives

    (s−χ′(s)⟨v,j⟩) t = 0.

The parenthesis is positive since s≥L, ‖v‖≤1 and |χ′|<L/2. Hence t=w=0. The tangent image is a d-dimensional subspace of the first ℝᵈ block and therefore equals that entire block. In particular it is the same at x and R(x).

Off the collar, χ is locally constant. The map D(v,s)=(v,a(s)v,b(s)v) satisfies D∘R=−D, and E is a translation of D near each such point. Differentiating gives dD at R(x), composed with the invertible dR at x, equal to −dD at x. Negating a linear subspace preserves it, so the two images agree there as well.

We have proved that E is an injective immersion. Its compact domain and Hausdorff target make it a topological embedding, hence a smooth embedding. The coincidence argument now gives the claim. For comparison with the formal statement, take d=2n+1 and N=3d and identify the three Euclidean blocks by concatenating their coordinates.
