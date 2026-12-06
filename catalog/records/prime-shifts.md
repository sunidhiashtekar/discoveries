# Prime shifts and repeated large prime factors

Lean reduction · Merged reduction

What would it take for repeatedly replacing every prime factor of k by its next prime to give 2k + 1? In the branch k = p²m with p ≥ 17 prime and at least two shifts, the proof excludes even and square cofactors and rules out inputs that are pure powers of p.

Two conditional cases remain for the cofactor: a power of a different odd prime with odd exponent, or a number with at least two distinct prime factors. The original OEIS conjecture remains outside this result. Sunidhi Ashtekar submitted this reduction. The parent reduction by RiverMint78 supplies the prime-shift lemmas used here.

## Evidence

- [Upstream record](https://github.com/lefttosolve2/open-math-agents/pull/137439)
- [Proof and replay](https://github.com/sunidhiashtekar/discoveries/blob/main/solves/prime-shifts/REPLAY.md)
- [Original sequence](https://oeis.org/A348511)
- [Upstream Lean check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46355193321/job/141637561580)
- [Pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/c85f8a906a39e105ab5dc754bb30025f462998ef/reductions/oeis-a348511.R1.H3.R1.lean)
- [LICENSE](../../solves/prime-shifts/LICENSE)
- [NOTICE](../../solves/prime-shifts/NOTICE)
- [REPLAY.md](../../solves/prime-shifts/REPLAY.md)
- [oeis-a348511.R1.H3.R1.lean](../../solves/prime-shifts/oeis-a348511.R1.H3.R1.lean)

[Portfolio record](https://sunidhiashtekar.com/contributions/#prime-shifts)
