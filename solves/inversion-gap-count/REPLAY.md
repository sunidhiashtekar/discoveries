# Counting paths in an inversion-sequence gap tree

The Lean theorem `Class110.initial_gap_count` gives exactly `binomial(2k, k)` distinct choice paths of length `k` from the tree's initial state. Paths retain multiplicity when different choices reach the same state. The first five counts, starting at zero steps, are 1, 2, 6, 20 and 70.

This abstract tree arose in Sunidhi Ashtekar's work with Codex on [Conjecture 2 of Callan, Jelínek, and Mansour (2023)](https://doi.org/10.37236/11603). The theorem counts paths in the tree for every length. The correspondence with the original inversion sequences is a further mathematical step. This record presents the completed tree theorem and a separate finite enumeration.

## Reproduce the theorem

Use Git, Elan, and Lake. Starting from the directory containing the four `.lean` files, run

```sh
proofs="$PWD"
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
objects="$(mktemp -d)"
lake env sh -ec '
  export LEAN_PATH="$2:$LEAN_PATH"
  for module in Class110Counting Class110FormalRecurrence Class110Kernel Class110GapFormula; do
    lean --root="$1" -o "$2/$module.olean" "$1/$module.lean"
  done
  printf "%s\n" "import Class110GapFormula" "#print axioms Class110.initial_gap_count" | lean --stdin
' replay "$proofs" "$objects"
```

The four source files compiled from scratch with Lean 4.33.1 on December 6, 2026. The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce the finite enumeration

Run `python3 check.py` from this directory with Python 3.9 or later. The program builds sequences one entry at a time and tracks which future values would complete a forbidden triple. It checks the dynamic counts against direct enumeration through length seven.

For each length through 14, the two lists of forbidden triples in Class 110 give the same count. At length 14, each side has 10,400,600 sequences. The two lists in Class 129 each give 266,023,710 sequences at length 14. These computations use the pattern sets specified by Callan, Jelínek, and Mansour. The all-length equivalences in their conjecture are outside the scope of this record.
