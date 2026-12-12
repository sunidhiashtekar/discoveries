# Central intervals of divisor sums in odd abundant prime-power extensions

**Sunidhi Ashtekar and Sarvesh Kapre** · [Paper](intervals.pdf) · [LaTeX source](intervals.tex)

For each of 1,081,191 odd primitive abundant numbers in a cofactor-bounded census, every integer from n/1791 through 1790n/1791 is a sum of distinct proper divisors (with integer endpoints rounded inward). The largest n is 10,607,280,608,162,042,595. The paper gives a sufficient condition using only the cofactor and proves a separate exact test for a new prime larger than the sum of the cofactor’s divisors. For example, 945 times any positive power of 1931 represents its half-target. [Melfi’s primitive conjectures](https://mathoverflow.net/questions/516513) · [JoshuaZ’s proposed large-prime obstruction](https://mathoverflow.net/a/516352)

The census includes all odd primitive abundant n with at least six distinct prime factors for which removing the entire largest prime power leaves at most 50 million. Primitivity allows perfect proper divisors. The scanner reports any qualifying perfect cofactor separately and found none here. Melfi’s general conjectures remain open. The checker-accepted Lean reduction proves the earlier single-target result. The new interval theorem is a paper proof. [Earlier squarefree construction by dotneet](https://github.com/lefttosolve2/open-math-agents/pull/114342) · [Lean cofactor reduction](https://github.com/lefttosolve2/open-math-agents/pull/224169)

## Reproduce the interval certificate

Use a C++17 compiler with unsigned 128-bit integers and Python 3.10 or newer. Both programs run offline.

```sh
c++ -O3 -std=c++17 cofactor_scan.cpp -o /tmp/odd-half-scan
/tmp/odd-half-scan 1 50000000 6 > /tmp/odd-half-rows.txt
python3 bands.py < /tmp/odd-half-rows.txt
```

The scanner reports 1,080,043 first-power and 1,148 higher-power extensions. The verifier prints the candidate count, cofactor count, maximum n, maximum endpoint fraction and its attaining tuple (cofactor, prime, exponent, lower endpoint).

```text
1081191 6348 10607280608162042595 3429/6143137 (51051, 19, 2, 27)
```
