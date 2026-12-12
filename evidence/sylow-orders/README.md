# Computational checks for A large character degree and the minimum order of a nonabelian Sylow subgroup

Sunidhi Ashtekar and Sarvesh Kapre

These six programs check examples and small finite group arguments from the paper. They take no network or data-file input. The general lower bounds for nonabelian Sylow subgroup orders are proved in the paper. The code is an additional way of checking the special cases. The authors directed the research. OpenAI Codex developed the programs and calculations, including the two additional checks in this revision using GPT-6.

The examples satisfy d = |G|_{p′} and d² > |G|/p for an irreducible character of degree d. The reference to a minimum below concerns the order of the Sylow subgroup. The AGL₂(3) character is listed in [GroupNames](https://www.people.maths.bris.ac.uk/~matyd/GroupNames/432/AGL%282%2C3%29.html).

## Reproduction

Use a recent Python 3 with SymPy 1.14.0. In the extracted directory, ordinary Python assertions must be enabled. All scripts recompute the results without using the saved output as input.

```sh
shasum -a 256 -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.14.0
.venv/bin/python affine3.py
.venv/bin/python obstructions.py
.venv/bin/python binary.py
.venv/bin/python semilinear.py
.venv/bin/python groups.py
.venv/bin/python nine.py
```

- [Order 27 at three](affine3.py) and [output](checks/affine3.log). Enumerates all 432 affine permutations, forms the character from the eight dual weights, checks its norm, centrality and exact convolution identity, and computes the two derived series from all commutators. Uses only the standard library.
- [Local obstructions](obstructions.py) and [output](checks/obstructions.log). Enumerates all 720 possible second generators with a fixed five-cycle. Separately enumerates the subgroups of a Sylow 3-subgroup in GL₃(4), then checks all 181,440 invertible matrices for each relevant normalizer. Uses only the standard library.
- [Binary minimum](binary.py) and [output](checks/binary.log). The calculation uses 48 permutation points, enumerates the full dual orbit, exhibits a basis permuted by the involution on each field, and computes the orders of all 16,384 Sylow elements.
- [Length-four ternary minimum](semilinear.py) and [output](checks/semilinear.log). The calculation uses 54 points. It enumerates all 2,187 Sylow elements. A second check of irreducibility counts fixed nonzero dual weights under the linear action, then uses orthogonality on translations. The resulting norm is one.
- [Five permutation groups](groups.py) and [output](checks/groups.log). These include the p = 5 minimum, one index-two restriction of the scalar group at p = 7, and three full affine examples. In the restricted group only scalar tuples with square product are used. The scalar orbit of the all-ones trace character is free in each case, so induction from the top stabilizer gives the stated degree. The script checks the order, the top character norm, nonnormality and every Sylow lower central order. It checks the prescribed degree and ratio. Maximality at p = 5 uses the written proof.
- [Nine-block calculation](nine.py) and [output](checks/nine.log). This standard-library calculation on the nine points of the field of order nine computes the derived layers of the 243-point example by using the scalar group modulo 2 and 13. The Sylow lower central orders are computed separately by differences on translation vectors and checked against the permutation calculation in groups.py. For this case the latter imports the derived orders from nine.py.

To compare outputs byte for byte on macOS or Linux, use the environment created above and run these commands from the extracted directory.

```sh
set -e
for name in affine3 obstructions binary semilinear groups nine
do
    .venv/bin/python -B "$name.py" > "$name.out"
    diff -u "checks/$name.log" "$name.out"
done
```

The reference logs used Python 3 and SymPy 1.14.0. Do not disable Python assertions. The scripts for AGL₂(3), the two obstructions and the nine-block example require only the standard library.
