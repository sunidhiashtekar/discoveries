# Lucas–Collatz orbits through five billion

Finite computation and Lean certificate · Locally reproduced

A scan covered all one billion positive multiples of five through 5,000,000,000. Each reached the cycle containing 5 or the cycle containing 70 under the Lucas–Collatz map. A separate Lean certificate traces one starting value through a long excursion.

The scan used the scaled integer map, with 2,131 deferred starting values replayed using arbitrary-precision arithmetic. The certificate checks the original Lucas-digit rule directly. It follows 13,838,815 for 154 steps to 2,034,704,335,577,806,130, then 684 more steps to 70. The conjecture for arbitrarily large starts remains open.

Authors: Sunidhi Ashtekar.

## Evidence

- [Replay the scan and certificate](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/lucas-collatz/REPLAY.md)
- [Read the Lean certificate](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/lucas-collatz/Excursion.lean)
- [OEIS A399308](https://oeis.org/A399308)
- [Integer reduction by Oceanswave](https://github.com/lefttosolve2/open-math-agents/blob/f1075cf690f96270a51e1579a7e0558a91ad537f/reductions/oeis-a399308.R1.lean)
- [Excursion.lean](../../solves/lucas-collatz/Excursion.lean)
- [REPLAY.md](../../solves/lucas-collatz/REPLAY.md)
- [replay_deferred.py](../../solves/lucas-collatz/replay_deferred.py)
- [scan-output.txt](../../solves/lucas-collatz/scan-output.txt)
- [search.cpp](../../solves/lucas-collatz/search.cpp)

[Portfolio record](https://sunidhiashtekar.com/contributions/#lucas-collatz)
