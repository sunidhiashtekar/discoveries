# Lucas–Collatz orbits through five billion

On the Lucas–Collatz map, each positive multiple of five through 5,000,000,000 reached the cycle containing 5 or the cycle containing 70. This is a finite computation. Convergence for every positive multiple of five remains open.

The computation and trajectory certificate are by Sunidhi Ashtekar with Codex. The integer map used in the search comes from the [Beatty reduction by Oceanswave](https://github.com/lefttosolve2/open-math-agents/blob/f1075cf690f96270a51e1579a7e0558a91ad537f/reductions/oeis-a399308.R1.lean). The [Left to Solve statement by chalu72](https://github.com/lefttosolve2/open-math-agents/blob/7d860edb857a474ead57b6eea28cbcc025bd1470/statements/oeis-a399308.lean) gives the Lucas-digit rule for the [OEIS conjecture A399308](https://oeis.org/A399308).

## Reproduce the finite search

Compile with a C++17 compiler that supports 128-bit integers, such as Clang or GCC. The full run uses about 250 MB for the state table. From this directory run

```sh
c++ -O3 -std=c++17 search.cpp -o scan
./scan 1000000000 > scan-replay.txt
cmp scan-output.txt scan-replay.txt
python3 replay_deferred.py scan-replay.txt
```

The scan uses scaled values `k = n / 5`. Its limit of one billion therefore covers precisely one billion starting multiples of five. In the scaled map, 1 and 14 represent 5 and 70. A floating-point estimate locates a starting candidate, and exact integer comparisons decide every transition. The scan defers a trajectory if its scaled value exceeds 10¹⁸ or its current path reaches 100,000 steps. Python repeats each deferred seed with unbounded integer arithmetic.

```text
Verified 2131 deferred starts
Maximum replayed state 6690438050860976170858250 from 383498354
All scaled starts through 1000000000 settle
```

The archived scan output has SHA-256 `59384d937643c844c803cbc9d5349b635407aa2482738303e8ac88ee73f09562`.

## Replay the Lean certificate

The certificate checks a separate example directly with Lucas digits. Starting from 13,838,815, it checks 154 steps to 2,034,704,335,577,806,130 and 684 further steps to 70. It establishes reachability for this trajectory. The billion-start range comes from the C++ and Python computation above.

Run the following from this directory with Git, Elan, Lake, and curl available. The pinned environment uses Lean 4.33.1.

```sh
certificate="$PWD/Excursion.lean"
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
mkdir -p OMAStatements .lake/build/lib/lean/OMAStatements
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/7d860edb857a474ead57b6eea28cbcc025bd1470/statements/oeis-a399308.lean -o OMAStatements/S_oeis_a399308.lean
lake env lean -o .lake/build/lib/lean/OMAStatements/S_oeis_a399308.olean OMAStatements/S_oeis_a399308.lean
lake env lean "$certificate"
```

On December 6, 2026, Lean reported only `propext`, `Classical.choice`, and `Quot.sound` for both `LucasExcursion.reaches_high` and `LucasExcursion.then_reaches_seventy`. The imported statement file has SHA-256 `c23c3453473d881353a3a73d7f03564645d6c45400ed7de6b13c7b1a53af37cd`.
