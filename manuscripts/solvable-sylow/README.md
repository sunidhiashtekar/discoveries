# A sharp derived-length threshold for a question on large character degrees

**Sunidhi Ashtekar and Sarvesh Kapre** · December 12, 2026 · [Preprint](threshold.pdf) · [LaTeX source](threshold.tex) · [Checksums](SHA256SUMS)

[Permutation check](verify.py) · [Recorded output](audit/solvable.log)

Let p be prime. Suppose the largest irreducible complex character degree b of a finite group G equals the part of the order coprime to p. Set R = b² / |G|. Consider the groups for which the Sylow p-subgroups fail to be normal and abelian.

- Among groups of derived length at most three, the proposed sharp supremum of R is 1/p. The proof twists a character by a linear character of order p, applies Itô's theorem to the second derived subgroup, and examines restriction to the resulting normal Sylow subgroup.
- At length four the proposed supremum is 1. It stays 1 if the Sylow class is prescribed as 1 + j(p − 1) for any j ≥ 1. For p = 2 this gives every class at least two. Derived length of the whole group and nilpotency class of a Sylow subgroup are different invariants.

[Simon's question and Robinson's comment](https://mathoverflow.net/q/304012) cover the metabelian case and the obstruction to an index-two quotient. Our [earlier affine family](https://github.com/sunidhiashtekar/discoveries/blob/5fccd178dbe562388e1a4225f2014569bbee7d80/manuscripts/affine-sylow/sylow.pdf) used nonsolvable groups. Neither the known degree-divisibility theorem of [Itô](https://doi.org/10.1017/S0027763000012162) nor the regular abelian wreath product class calculation of [Liebeck](https://doi.org/10.1017/S0305004100036719) is claimed as new. The contribution to check is the pair of sharp bounds and the solvable examples at prescribed Sylow class. The Lean proof of the separate order-2880 affine counterexample does not formalize these results.

## Independent checks on the examples

Run in a fresh Python 3.10 or newer environment with assertions enabled.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.14.0
.venv/bin/python -B verify.py
```

The program constructs finite fields from quotient rings and verifies their nonzero elements have inverses. It generates a permutation action on blocks of Q points. For the length-four case the block set is the orbit of an additive subspace under affine maps. The stabilizer includes all scalars preserving the subspace. Counting cosets of the translation subgroup alone can give too many blocks.

SymPy computes the group orders, derived series, Sylow subgroup orders, normality and lower central series directly from the generators. The degree check uses the character of the tensor construction. To check its norm without enumerating the entire group, sum over each top permutation. A cycle of length s contributes the trace of the product of its s base matrices. Each possible product occurs exactly |A|^(s−1) times. The script evaluates the resulting sum of squares using the complete affine character table column of fixed point counts minus one. It checks that the norm is one and tests the ratio using exact fractions.

The cyclic examples test the sharpness construction at p = 2 and 3. For p = 2 and q = 4, the four singletons give Sylow class three and the six lines give class two. At p = 3 the three singletons give class three. These five checks exercise the examples. The infinite-family proof and maximality argument in the cyclic case require the manuscript.

The example checks were run locally. This is a preprint and has not been peer reviewed.

## Attribution and reuse

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The authors directed the project through research planning, discussion and prompting. OpenAI Codex developed the argument, prepared the verification code and drafted the text. The paper gives the contribution statement.
