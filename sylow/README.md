# A counterexample to the normal abelian Sylow question

[The question](https://mathoverflow.net/q/304012) asks whether a finite group must have a normal abelian Sylow 2-subgroup when its largest irreducible complex degree is the odd part of the order and the square of that degree exceeds half the order. The two numerical hypotheses hold together in the affine group of the plane over the field with four elements. Its order is 2,880 and the degree is 45. The subgroup conclusion fails.

Read [the two statements](Challenge.lean) first. `AffineSylow.witness` supplies the group. `AffineSylow.disproof` applies that witness to negate the universal implication, with the strict inequality expressed using integers. The two placeholders in the comparison file are intentional. The [proof](Solution.lean) is independent of that file and has no placeholders.

## How the certificate works

The concrete multiplication law is the affine action of invertible two by two matrices on translations. In a normal Sylow 2-subgroup, uniqueness would put every involution in the same subgroup. A shear and a translation are involutions that do not commute. This excludes a subgroup with both requested properties.

The signed permutation representation acts on 45 cosets. The character calculation uses the field trace of a shear parameter plus a translation coordinate. One trace is 45, 75 are −3, 180 are 1 and the other 2,624 vanish. The sum of the squared traces is 2,880, so the character has norm one. Orthogonality bounds the square of every other irreducible degree by 855. The Lean proof of the trace identity uses kernel reduction. The optional Python program computes the histogram separately.

The [joint manuscript](https://github.com/sunidhiashtekar/discoveries/blob/5fccd178dbe562388e1a4225f2014569bbee7d80/manuscripts/affine-sylow/sylow.pdf) also treats arbitrary dimensions. The formal results here cover the finite witness and the full negative answer. There is no claim of a Lean proof of the general family.

## Reproduction

From this directory with Elan and Python 3 installed, run

```sh
lake exe cache get
lake build Challenge Solution
lake env leanchecker Solution
printf 'module\nimport Solution\n#print axioms AffineSylow.witness\n#print axioms AffineSylow.disproof\n' | lake env lean --stdin
python3 verify.py
```

On a supported Linux installation with Comparator, run `lake comparator --config=comparator.json --paranoid`. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

Sunidhi Ashtekar and Sarvesh Kapre contributed to research direction, planning, discussion and prompting. Codex developed the proof and performed the port. The statement follows the [archived encoding](https://github.com/sunidhiashtekar/discoveries/blob/5fccd178dbe562388e1a4225f2014569bbee7d80/solves/left-to-solve/inputs/6f97c0aedf5bb4b15c5b27df067047867471957c/mo-304012.lean) credited to @petepp2. This version derives from [our original proof](https://github.com/lefttosolve2/open-math-agents/pull/227575). The [later upstream adaptation](https://github.com/lefttosolve2/open-math-agents/pull/230247) explicitly credits it.

The code in this snapshot is released under Apache 2.0. Cited material remains under its own terms.
