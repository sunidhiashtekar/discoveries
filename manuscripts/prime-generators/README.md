# Prime-representing constants from reachable primes in dyadic bands

Sunidhi Ashtekar and Sarvesh Kapre

For each fixed real exponent c > 4/3, the paper gives a construction of arbitrarily large A whose prescribed floors are prime at every positive index, and proves that the set of these A has a least member. Choosing c to be the golden ratio gives existence for the definition used by OEIS A382260 and A382261. Identifying the listed decimal digits or the initial primes in the least chain is a separate question. [Manuscript](generators.pdf) · [LaTeX](generators.tex)

## What Lean checks

The first theorem checks all three exponent inequalities on 4/3 < c ≤ 2. The second theorem derives the golden-ratio statement from one explicit analytic hypothesis, the γ = 3/8, ε = 1/100 instance of Matomäki’s Lemma 10. The proof uses the archive’s statement, existing reduction and prime-counting seed. The reduction credits ryouiki for the leastness argument. The analytic estimate comes from the literature. The full variable-exponent theorem has a written proof. [Exponent inequalities](Exponents.lean) · [Golden-ratio expansion](Expansion.lean) · [Project PR](https://github.com/lefttosolve2/open-math-agents/pull/222539)

From this directory, with Python 3 and the cached formal-conjectures checkout described in the proof archive, run the following. The script builds two imported modules in a temporary directory and reports the axioms for each conclusion.

```sh
python3 replay.py /path/to/fc
```

## Related work

Matomäki’s Lemma 10 bounds how many disjoint short intervals in a dyadic band can contain few primes. Her paper obtains continuum many generators at c = 2. Järviniemi’s Theorem 1.3 proves existence for c ≥ 20/11. Here the parent set is the entire reachable subset of a dyadic band. Enough children survive collectively to propagate its lower cardinality bound. We found no earlier source giving this same range by this argument in the literature checked. The manuscript awaits independent review. [Matomäki, pp. 312–313](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Primerepfunc.pdf#page=7) · [Järviniemi, Theorem 1.3](https://arxiv.org/pdf/2212.10965#page=2)

The published replay script rebuilt its imports and both theorems on the pinned checkout. The imported statement file declares the target with a placeholder. Both proved theorems report only the three standard axioms. [Kernel output](kernel-audit.txt)
