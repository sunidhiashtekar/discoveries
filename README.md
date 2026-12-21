# Sunidhi Ashtekar’s research archive

Proofs, published papers, and reproducible research records in circuit complexity, combinatorics, graph theory, perception, and signal processing.

[Selected discoveries](https://sunidhiashtekar.com/discoveries/) · [Search all contributions](https://sunidhiashtekar.com/contributions/) · [Browse the catalog on GitHub](catalog/README.md)

[Joint manuscripts with Sarvesh Kapre](manuscripts/README.md) · [Sarvesh’s research archive](https://github.com/sarveshkapre/discoveries)

[December 11 results and attribution](manuscripts/2026-12-11-results.md) · [December 7 proof report](manuscripts/2026-12-07-proof-report.md)

## Mathematical proofs and counterexamples

- **Thirteen sets force six to share a pair.** If a union-closed family has thirteen sets of size at least two, six must share a pair of points. Twelve can fall short. For six sets to share k points the exact threshold is (k² + 5k)/2 + 6. [Hexagon v1](https://hexagonmath.org/2612.05221v1) · [DOI 10.5281/zenodo.25468398](https://doi.org/10.5281/zenodo.25468398) · [Lean proof for finite families](https://github.com/sarveshkapre/discoveries/tree/11d70c015673372fdd35b466b3a3c5f23badf637/collaborations/panurge-union-thresholds)
- **Seven integers maximize weighted divisor sums for every nonpositive exponent.** With a suitable positive penalty for each exponent, the complete list is 1, 2, 6, 12, 60, 2,520 and 720,720. The gap at 120 disproves Switkay’s conjecture. [Preprint](https://www.alphaxiv.org/abs/2612.universal-maximizers-weighted-divisor-sums) · [Proof and code](https://github.com/sarveshkapre/discoveries/tree/11d70c015673372fdd35b466b3a3c5f23badf637/collaborations/switkay-divisor-maxima)
- **The first two exceptions to the squared-totient bound are 33 and 482,254.** At 482,254 the least witness is 249,278,581,071. Whether every positive input has a witness remains open. [Hexagon preprint, v1](https://hexagonmath.org/2612.02248v1) · [Cited in Wolfram MathWorld](https://mathworld.wolfram.com/TotientFunction.html) · [OEIS A248035](https://oeis.org/A248035) · [Three-page paper](manuscripts/squared-totients/minimum/minimum.pdf) · [Data and verifier](manuscripts/squared-totients/minimum/README.md) · [Earlier version](manuscripts/squared-totients/bound.pdf)
- **A Sylow subgroup question changes at derived length four.** Under Simon’s hypotheses, a normal abelian Sylow 2-subgroup is guaranteed through derived length three. At length four we give counterexamples of every Sylow class from two upward. [Hexagon preprint, v1](https://hexagonmath.org/2612.01835v1) · [Three-page proof](manuscripts/solvable-sylow/threshold.pdf) · [Five example checks](manuscripts/solvable-sylow/README.md) · [Additional checks for the minimum nonabelian Sylow orders](evidence/sylow-orders/)

- **Two families of inversion sequences have the same size.** For every positive length n, both pattern-avoidance classes in Conjecture 2(1) of Callan, Jelínek and Mansour have exactly $\binom{2n-2}{n-1}$ members. Lean checks the original definitions and both counts. [Proof and replay](solves/inversion-gap-count/REPLAY.md) · [Hexagon preprint, v1](https://hexagonmath.org/2612.01523v1) · [Archived manuscript](solves/inversion-gap-count/class-110.pdf) · [Palomar registration for Class 110, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000044&version=1) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49045345280)
- **A missing entry in a proposed finite list.** The number 321,253,732,800 satisfies all four divisor conditions in the formal version of OEIS A328549. The number appears in related tables but is absent from the proposed list. [Question](https://oeis.org/A328549) · [Lean disproof](solves/left-to-solve/proofs/oeis-a328549.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/228690)

- **Three divisor identities hold on the same infinite family.** Taking the divisor sum and counting divisors in either order gives 480. Counting distinct prime factors gives 6 in either order, and counting with multiplicity gives 12. [Two-page proof and arithmetic checks](manuscripts/divisor-commutation/README.md)
- **An earlier construction helped prove [OEIS A076361](https://oeis.org/A076361) infinite in Lean.** [czm111111’s proof](https://github.com/lefttosolve2/open-math-agents/pull/274390) combines a sieve with [the multiplier method I submitted](https://github.com/lefttosolve2/open-math-agents/pull/227090). The [source credits the construction](https://github.com/czm111111/open-math-agents/blob/d233110d7eb2a5aa5944c145a18921afa4e1327d/proofs/oeis-a076361.lean#L9082-L9084) and verifies all eight cases for the divisor-count identity.

- **Four primitive roots at every prime above 13.** Two primitive roots can be chosen so their ordinary sum is below the prime and both their sum and the product of all three are primitive roots. The finite check supplies 362,240 explicit witnesses for Sun’s conjecture. [Paper and reproducible certificate](manuscripts/primitive-root-sums/README.md)

- **A Brownian path spends a definite time outside an inner region before exit.** The mean is at least the squared boundary separation divided by four times the dimension. This makes two hypotheses of a proposed elliptic existence test incompatible. [Paper and Lean checks](manuscripts/annulus-exit/README.md)

- **A large character degree still allows highly nonabelian Sylow subgroups.** Affine groups answer Simon’s question negatively in every nilpotency class from two upward. The order-2,880 example has a complete Lean disproof. [Paper and checked example](manuscripts/affine-sylow/README.md) · [Palomar registration for the counterexample, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000045&version=1) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49045696787)

- **Reordering outer distance bands strictly increases the permanent.** At order 300 the natural order beats all other arrangements of the last eleven bands. The theorem holds for every order from 48 onward. [Paper and exact checks](manuscripts/toeplitz-bands/README.md)

- **Odd abundant numbers have long intervals of divisor sums.** For all 1,081,191 numbers in a cofactor-bounded census, every integer between n/1791 and 1790n/1791 is a sum of distinct proper divisors. [Theorem, census and verifier](manuscripts/odd-abundant-half/README.md)

- **The 840-digit repunit sets the 24th record.** It has 73 distinct prime factors, as Chai Wah Wu predicted in 2019. The next record lies between 961 and 1260 digits. [Paper and offline certificate](manuscripts/repunit-records/README.md)

- **Prime-pyramid rows converge to the greedy sequence.** The first ⌊cn/log n⌋ entries agree for every fixed c below 2 and all sufficiently large row lengths n. The proof determines how many vertices a prime-sum graph can lose and still have a spanning path between prescribed endpoints. [Paper and checks](manuscripts/prime-pyramid/README.md)

- **Every integer greater than one recurs in A355476.** In Sycamore’s divisor-count walk, every integer from 2 onward appears infinitely often. The first-appearance questions for primes remain open. [Three-page proof and Lean replay](manuscripts/divisor-walk/README.md)

- **How many distinct oblongs make a square?** Seven pieces suffice only at sides 16 and 22. Eight pieces give 62 layouts up to symmetry. Requiring full cuts raises the minimum to nine. [Paper, earlier examples and replay](manuscripts/oblong-square-tilings/README.md)

- **Products of three consecutive integers.** Every finite list of fixed rational rescalings misses an entire arithmetic progression of sums. This explains a limitation of an earlier search that reached 100 million. [Paper and checks](manuscripts/three-factor-transfers/README.md)

- **Sums with prescribed least common multiple.** Eight terms with LCM 8! realize every sum from 153 through 154,432. The next sum needs a different LCM, and 9! works. For large orders, the paper proves a growing interval from the minimum. [Paper and checks](manuscripts/lcm-interval/README.md)

- **Prime Toeplitz permanents.** Assigning primes in increasing order gives a permanent within a fixed factor of the minimum, however large the matrix grows. The conjecture asks whether increasing order always attains the minimum. [Paper and checks](manuscripts/prime-toeplitz/README.md)

- **Logarithmic volume forms.** Determined exactly which coordinates can stay fixed in a change of variables at a crossing. For a quadratic perturbation, choosing the fewest coordinates to change can encode minimum vertex cover. [Paper and reproducible checks](manuscripts/log-crossing/README.md)

- **Union-closed families.** If every set contains at least two points and no pair appears in fourteen sets, fifteen points suffice to keep all sets distinct and of size at least two. An example needs all fifteen. The paper gives the exact bound for every size and frequency. [Proof and replay](manuscripts/union-closed/README.md)

- **Analytic spread under coordinate quotients.** Characterized when deleting variables lowers dimension by the number of generators removed. A four-cycle shows how the count can fail. [Paper and finite checks](manuscripts/analytic-spread/README.md)

- **Golden-ratio prime generators.** Gave a construction of a least prime-generating constant for every fixed exponent above 4/3, including the golden ratio. The proposed digits of the least constant remain unverified. [Preprint and Lean checks](manuscripts/prime-generators/README.md)

- **Nearly self-distributive Laver tables.** Constructed tables with fast-growing row periods where self-distributivity fails but holds on an arbitrarily large fraction of triples. The same construction preserves any classical identity on a large subalgebra. [Paper](manuscripts/laver-families/lifts.pdf) · [Finite replay](manuscripts/laver-families/check.py)
- **Two formulas for Steenrod squares.** The symmetric factor st(s+t) converts one formula into the other in each degree. AndrewG179 had checked the argument over the field of two elements. Our note gives the calculation for arbitrary module coefficients. [Note](manuscripts/steenrod-symmetry/symmetry.pdf) · [Lean proof](solves/left-to-solve/proofs/mo-180636.lean)
- **Identities in fake Laver tables.** Every identity valid at all levels must use each variable equally often on both sides. An exact counting formula reproduces all eleven published counts of self-distributive triples. [Paper](manuscripts/fake-laver/densities.pdf) · [Counting program](manuscripts/fake-laver/count.py)
- **Frames in E₈.** One can choose one vector from each of the 135 coset frames. An eleven-frame parity obstruction rules out a choice meeting every orthogonal frame exactly once. The certificate uses the 1995 construction of Kernaghan and Peres. [Verification note](manuscripts/e8-frames/frames.pdf) · [Arithmetic replay](manuscripts/e8-frames/verify.py)
- **Parallel tangent planes.** Constructed an embedding of every odd sphere for which each continuous self-map sends some point to one with parallel tangent plane. [Paper](manuscripts/tangential-spheres/spheres.pdf) · [Lean replay](solves/left-to-solve/packages/tangential-odd-spheres/README.md)
- **Two interior crossing sites.** Proved that drawing every segment between a set of planar points in general position can never produce exactly two distinct interior crossings, even with concurrent segments. [Paper](manuscripts/two-crossings/crossings.pdf) · [Finite check](manuscripts/two-crossings/check_matchings.py)
- **Class transpositions.** Proved a sharp orbit bound of 2ᵗ for t generators with common-base moduli. With unrestricted moduli, three generators can produce a 94-point orbit in a finite group. [Paper and replay](manuscripts/class-transpositions/README.md)
- **Random graph eigenvectors.** For two-regular graphs at half the rows and columns, the fourth moment is 53/192. This exceeds the Wachter prediction by 1/384. [Paper and replay](manuscripts/spectral-moments/README.md)
- **Five-by-five pivot growth.** Certified that no sufficiently small perturbation of the known candidate increases growth, across all 24 normalized entries and every pivot tie choice. The global bound remains open. [Paper and replay](manuscripts/pivot-growth/README.md)
- **Deterministic shifts.** Every interval-valued presentation of the full interval shift has two outputs that differ at exactly one time. One extra scalar channel lets us reconstruct a whole missing site. [Paper](manuscripts/deterministic-shifts/shifts.pdf) · [Lean proof](solves/left-to-solve/proofs/mo-163171.lean)
- **Two bases in a Hausdorff space.** The connector space of a graph admits a σ-discrete base exactly when the graph is countably colorable. The complete-graph case recovers bufoproover’s earlier example. [Corrected paper](manuscripts/hausdorff/ashtekar.pdf) · [Earlier construction](https://github.com/lefttosolve2/open-math-agents/pull/188471) · [Our Lean proof](solves/left-to-solve/proofs/mo-467765.lean)
- **Orientable genus of K(m,2,2,2).** Extending an embedding by two vertices adds six quadrilateral faces. The Lean proof covers every positive m. For m ≥ 6 the formula also follows from the join theorem of Ellingham and Stephens. [Formalization preprint](manuscripts/orientable-genus/genus.pdf) [Lean proof and credits](solves/left-to-solve/proofs/mo-157894.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/218972)
- **Sun’s coprime permutations.** Proved the registered permutation exists for every positive index except 2, 5 and 11. JinhyeokYun previously gave a sufficiently-large-index argument and supplied residue words used in the finite witnesses. [Preprint](manuscripts/coprime-successor-permutations/permutations.pdf) · [Earlier result](https://github.com/lefttosolve2/open-math-agents/pull/144164) [Lean proof](solves/left-to-solve/proofs/oeis-a229130.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/222312)
- **A countable space and its extensions.** Constructed a countable subsequential space which cannot embed in any sequential space with a countable k-network, answering the first question in the source. [Lean proof](solves/left-to-solve/proofs/mo-292129.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/220955)
- **Infinite pawn walks.** Classified every starting square with an infinite walk. Their labels follow four quadratic formulas. Extends bdolan02’s proof of how the walks reach the boundary. [Preprint](manuscripts/pawn-walk/pawn.pdf) · [Direct simulation](manuscripts/pawn-walk/replay.py)
- **A primorial counterexample.** Verified zhoubobby’s counterexample to Sun’s congruence conjecture at 3¹⁶. None of the 43,046,720 earlier primorials matches the final residue. [Verification note](manuscripts/prime-suffix/primorial.pdf) · [Direct replay](manuscripts/prime-suffix/replay.cpp)
- **Ranks at six times a prime.** The largest missing count is 30. Its interval [32, 36) contains no prime. Continued fractions and explicit prime-gap estimates cover every larger count. [Paper and reproducible checks](manuscripts/prime-support/README.md)
- **Double deletion.** Transferred PianothShaveck’s convergence proof for A323831 to the run-based definition of A323830 by showing the two digit maps agree on every input. [Verification note](manuscripts/digit-deletion/digits.pdf) · [Lean proof and credits](solves/left-to-solve/proofs/oeis-a323830.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/220692)
- **A degenerate wave equation.** Verified that the prescribed quadratic coefficient admits no square-integrable pair of fields in the smooth-test formulation. The preprint gives the exact threshold of one half for this relaxed problem and credits the other cutoff proof. [Preprint](manuscripts/wave-flux/flux.pdf) · [Lean proof](solves/left-to-solve/proofs/mo-354948.lean)
- **Triangle-free matrix rank.** Established the proposed inequality for matrices of order at most 27 or rank at most 8. [Submission](https://github.com/lefttosolve2/open-math-agents/pull/219692)

The December 11 [replay archive](solves/left-to-solve/README.md) includes 134 proofs of statements or subproblems, 172 reductions, and one statement correction. Each entry links to its source file. The pinned checker and archived dependencies support local replay. Public submission decisions are recorded separately from the formal arguments.

## Cite this archive

The DOI below identifies the December 6 archive only. Cite the individual preprints for later work.

Ashtekar, S. (2026). *Sunidhi Ashtekar’s research archive* (Version 1.0.0) [Data set]. Zenodo. [10.5281/zenodo.24908767](https://doi.org/10.5281/zenodo.24908767)

The DOI identifies this version of the collection. Each catalog entry lists the original authors and sources for the individual work. See the [machine-readable citation](CITATION.cff) and [GitHub release](https://github.com/sunidhiashtekar/discoveries/releases/tag/v1.0.0).

## Start with a result

| Result | What the evidence establishes |
| --- | --- |
| [Adding one term cuts a circuit from 11 gates to 8](solves/circuits/highlights/seven-input-family/README.md) | A locally checked proof gives exact gate counts for 16 related functions. The eight-gate circuit reuses an intermediate result in both output branches. |
| [Gate counts for 52 signed six-input functions](catalog/records/three-signed-families.md) | Explicit circuits and matching lower bounds give an exact minimum of ten gates for six labeled functions and eleven for the other 46. The record links to the local Lean proof collection. |
| [Lucas–Collatz orbits through five billion](solves/lucas-collatz/REPLAY.md) | The search checked one billion starting values. A separate Lean certificate traces one orbit for 838 steps. |
| [An 11 × 11 Delacorte grid](solves/delacorte-grid-certificate/REPLAY.md) | A Lean certificate verifies the cost of a layout from Al Zimmermann’s contest archive. An independent Python calculation gives the same 429,647. The conjectured minimum of 429,467 remains open. |
| [Recognizing cyclists’ hand signals](catalog/records/vulnerable-road-users-hand-signals.md) | In our published evaluation, the pose-based system recognized six gestures with 92% accuracy at ten frames per second. The paper record names the coauthors and links to the original IEEE publication. |

## What is in the archive?

As of December 6, 2026, the catalog contains 141 records. The entries count papers, submissions, and locally verified collections. A theorem can appear in a collection and in a later submission.

| Collection | Contents |
| --- | --- |
| [Small Circuits](community/small-circuits/README.md) | 75 public submissions. Upstream [merged 37 proofs](community/small-circuits/results.md), including 19 exact minima. The checker accepted 31 more whose pull requests closed without merging. Six stopped at intake and one unit retired before checking. Individual records link to the upstream decisions. |
| [Local proof and certificate collections](solves/circuits/README.md) | 46 collections with source, checksums, and a declaration index. Bounds, exact minima, and unresolved cases are described individually. |
| [Circuit construction benchmark](solves/monotone-construction-benchmark/README.md) | On 75 reference functions, factoring increased the number of matching constructions from 13 to 20. All gate programs and the search are available for replay. |
| [Left to Solve](community/left-to-solve/README.md) | The earlier register records the first contributions. The [December 11 archive](solves/left-to-solve/README.md) links the current proof files and the [manuscript index](manuscripts/README.md) records journal submissions. |
| [Class 110 of the inversion-sequence conjecture](solves/inversion-gap-count/REPLAY.md) | Lean proves the central binomial formula for both original avoidance classes at every positive length and verifies their equality at length zero. |
| [Delacorte certificate](catalog/records/delacorte-grid-certificate.md) | A separate, locally checked certificate for a particular grid. |
| [Biodivine](community/biodivine/README.md) | An independently replayed consistency audit of Boolean model 097. The pull request remains open. |
| [Published papers](data/papers.json) | Four coauthored IEEE conference papers, with author lists, evaluation details, and DOI links. |

## Reproduce and inspect

- [Catalog](catalog/) contains a readable page per result, including the scope of the claim and its sources.
- [Community registers](community/) link public submissions to upstream decisions.
- [Solves](solves/) contains local proofs, replay guides, and an independently executable grid check.
- [Evidence](evidence/) contains pinned upstream proof files. The [submission data](data/submissions.json) links the source revisions, decisions, and checker receipts.
- [Data](data/) contains machine-readable records and the [SHA-256 manifest](data/artifacts.sha256). Separate [upstream references](upstream.json) identify the source projects.

Run the integrity check from the repository root with Python 3.10 or later.

```sh
python3 scripts/verify.py
python3 solves/delacorte-grid-certificate/verify_grid.py
```

The integrity check validates the catalog, evidence hashes, and record relationships. To replay a proof, use its recorded Lean toolchain and the instructions beside the source. See [Updating a record](CONTRIBUTING.md) to add or refresh evidence.
