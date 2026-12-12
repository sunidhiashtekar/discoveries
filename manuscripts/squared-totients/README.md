# The first two exceptions to a quadratic bound for sums of squared totients

**Sunidhi Ashtekar and Sarvesh Kapre** · December 12, 2026 · [Preprint](bound.pdf) · [LaTeX source](bound.tex) · [Checksums](SHA256SUMS)

[OEIS A248035](https://oeis.org/A248035) asks about the least positive m for which m+n divides φ(m)²+φ(n)². The claim here is the strict lower and weak upper bound

    232568920516 = 482254² < a(482254) ≤ 7657568896948.

The [note](bound.pdf) shows that 33 and 482254 are the first two exceptions. For 482254 the upper bound has a short integer certificate and the lower bound depends on a full finite computation. The exact minimum there and general existence are open.

## Check all smaller inputs

Run `python3 prefix/verify_prefix.py` from this directory with standard Python. The [verifier](prefix/verify_prefix.py) reads the [first table](witnesses-through-100000.tsv.gz) and the [new second table](prefix/witnesses-100001-482253.tsv.gz) in sequence. Each line gives the input and one witness, separated by a tab. It rejects missing or repeated indices and tests positivity, the upper bound and divisibility by recomputing the totients using trial division. For 33 it counts coprime residues directly to verify that 1523 is the least witness. The other rows need only one bounded witness apiece. See the [verification log](audit/prefix.log).

Of the 382253 new rows, an increasing sieve found 376448 with m ≤ 1000000. For the remaining 5805, set m = tq for a prime q not dividing t. Write g = gcd(n,t), a = n/g and b = t/g. A witness requires a + bq to divide (bφ(n))² + (φ(t)(a+b))² by reduction modulo a + bq. This divisor is coprime to b. The [cofactor search](prefix/cofactor.py) removes factors supported on b, tries the remaining divisors, and always retests the full original equation. No completeness assumption about this candidate search is needed.

With the dependencies below, `python3 prefix/regenerate.py` repeats the sieve and cofactor search in a temporary directory, verifies the combined range, and compares the new rows with the saved ones. The [recorded rerun](audit/prefix-rebuilt.log) matched all 382253 new lines byte for byte. A different valid witness would suffice for any row other than 33.

## Reproduce the exclusion at 482254

Use Python 3.10 or newer, python-flint 0.9.0 and a C++17 compiler with 128-bit integer support. From this directory run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python reproduce.py
.venv/bin/python reproduce.py --full
```

The first command using the script checks a prime obstruction, a witness above the bound, integer sizes, both engines on four controls, and two tables of auxiliary witnesses. The full command compiles the C++ source in a temporary directory and reruns both exhaustive engines. Allow tens of minutes on a laptop. The program checks completion messages and raises on incomplete output or a witness. Keep Python assertions enabled. No saved output is read by the verification programs.

For n = 33 both engines must finish without finding a bounded witness. At 35, 37 and 167 each engine finds a witness that the driver verifies independently. The auxiliary compressed tables certify existence of bounded witnesses at 1 through 100000 except 33 and at 5731 of 5732 safe primes or their doubles from 100001 through 1000000. They do not enter the proof of the lower bound.

## Formal scope

The optional `repeated` directory contains a separate partial Lean development. It handles repeated prime factors above 10000, gives the cofactor identity, excludes prime and prime-square witnesses at any size, and checks the large explicit witness. It leaves the general smooth and single-occurrence cases to computation. It cannot certify the main result by itself.

In a Lake project with Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, set REPEATED to the absolute path of the repeated directory and run

```sh
export REPEATED
lake env sh -c 'cd "$REPEATED" && sh replay.sh'
```

The generated Lean files include all 2325 cofactor cases. The [fresh replay](audit/totient-lean.log) checked all 37 ranges, one overlapping pilot and the combined theorem. The pilot is not an input to the combined proof. The standalone copy defines the conjecture explicitly to remove an external statement import.

## Attribution and reuse

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The authors directed the project through research planning, discussion and prompting. OpenAI Codex developed the argument, prepared the verification code and drafted the text. The paper gives the contribution statement.
