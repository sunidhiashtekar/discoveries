# Exact minimum for the second exception in OEIS A248035

[Read the paper](minimum.pdf) · [TeX source](minimum.tex) · [Sun’s question](https://oeis.org/A248035) · [Original sequence entry](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A248/A248035.seq)

The least positive m such that m+n divides φ(m)²+φ(n)² is 249278581071 at n = 482254. This is 16709660555 above n². The only earlier exception is n = 33, whose least witness is 1523. This computer-assisted result concerns the bound. Whether every positive n has a witness remains open.

## Reproduce the calculation

Unpack the archive. Run these commands from the folder containing this file. The first verifies the manifest on macOS. On Linux use `sha256sum -c SHA256SUMS`.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B reproduce.py
python3 -B reproduce.py --full
```

Use Python 3.10 or later and a C++17 compiler with unsigned __int128 and thread support. Set CXX to a compiler path if needed. The direct calculation uses the Python standard library. The quick command verifies the witness arithmetic, the unbounded prime obstruction, every earlier input and 12 controls. The full command also tests the entire range of 249278581071 integers in two disjoint parts and independently rechecks the final interval. Allow several minutes on a modern desktop. Use `--threads 1` to run each C++ program with a single worker instead of four.

For an additional check by an independent divisor algorithm, run the following in an environment with python-flint 0.9.0.

```sh
python3 -B reproduce.py --full --flint
```

The [driver](reproduce.py) compiles fresh binaries in a temporary directory, validates arithmetic and coverage independently of the expected logs, then requires matching output. It runs the optional divisor calculation in one additional process. No program reads the output of another to decide which witnesses to report.

## Evidence to inspect

| Part | Method | Result |
|---|---|---|
| [Earlier inputs](prefix/verify_prefix.py) | Consecutive rows in [table one](witnesses-through-100000.tsv.gz) and [table two](prefix/witnesses-100001-482253.tsv.gz). Trial division recomputes both totients. Direct counting handles 33. | [482252 bounded witnesses and one exception](checks/prefix.log) |
| [Small factors](smooth.cpp) | Append nondecreasing primes, testing 1 and every child before pruning. Workers receive descendants at the first prefix of size at least 64. | [80759581758 tests, no hit](checks/smooth.log) |
| [Large factor](prime_scan.cpp) | Sieve odd primes q above 500000 in disjoint blocks. Test all t through floor(M/q) using a totient table. | [168518999313 tests, one hit](checks/primes.log) |
| [Partition check](coverage.cpp) | Count primes and sum them at distinct floor quotients. Recover each part's count and sum without the factor tree. | [Counts and both sums agree](checks/coverage.log) |
| [Alternative large-factor check](cofactors.py) | Factor the reduced integer in Lemma 2 for each t. Enumerate all divisors up to the limit, then retest the full modulus. | [498556 rows, 8958393 divisors, 8 prime pairs, one hit](checks/large.log) |
| [Final interval](interval.cpp) | Independently sieve consecutive blocks from N²+1 through M, with a full 128-bit remainder at each step. | [16709660555 tests, one hit](checks/interval.log) |

The counts in the two main parts sum to M. The reported input sums and the interval sum of totients wrap modulo 2^64. The divisibility tests do not wrap. Counts and sums are checks on coverage, never certificates that no value was missed. The proof of coverage uses unique prime factorization and the size of the cutoff. The optional divisor check also allows primes below the cutoff and can therefore overlap the first part.

The count sieve starts with all integers from 2 through x. For each prime p and each x ≥ p² in descending order it subtracts the surviving counts between p and floor(x/p), inclusive, and p times their sum. Those products have least prime factor p. Values queried at floor(x/p) are available since floor(floor(M/i)/p) = floor(M/(ip)). The small table also checks the prime statistics through floor(√M) by Eratosthenes.

## Formal scope

The [Lean source](lean/Minimum.lean) and [kernel replay](checks/lean.log) establish the new witness, the divisor identity and stripping step, and the reasoning from the exclusions to the exact minimum and failure of the bound. The two finite exclusions are hypotheses of `least_of_checks`. The tables and exhaustive scans are checked by programs outside Lean.

With elan installed, use the pinned toolchain and Mathlib revision recorded in the lean directory. On a fresh checkout download Mathlib's cache before building.

```sh
cd lean
lake exe cache get
sh replay.sh
```

The [replay script](lean/replay.sh) builds the file, runs leanchecker, prints the statements and lists the axioms of all seven results. No generated Lean objects or local package links are required in the archive.

## Provenance

Sunidhi Ashtekar and Sarvesh Kapre contributed equally to planning, discussion and prompting. OpenAI Codex developed the mathematics, programs and manuscript. The [earlier public version](https://github.com/sunidhiashtekar/discoveries/tree/fe8d859ce24c670a9591838067c333c03128a7e9/manuscripts/squared-totients) supplies the prefix tables, their generation programs and the earlier upper bound. This revision determines the minimum at 482254. It is part of the same project. Independent review and priority checks remain appropriate.
