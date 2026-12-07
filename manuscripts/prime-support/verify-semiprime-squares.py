"""Exact finite inputs for the semiprime-square proof in first-occurrences.md."""
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parent


def support(n):
    primes = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            primes.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        primes.append(n)
    return primes


def smooth_values(limit, primes):
    values = [1]
    for p in primes:
        new = []
        for value in values:
            while value <= limit:
                new.append(value)
                value *= p
        values = new
    return values


def rank(n):
    return len(smooth_values(n, support(n)))


def main():
    witnesses = [0] + list(map(int, (root / "small-witnesses.txt").read_text().split()))
    assert len(witnesses) == 1520
    for n, k in enumerate(witnesses[1:], start=1):
        assert 0 < k <= 10**6 and rank(k) == n
    found = []
    candidates = 0
    for m in range(2, isqrt(10**6) + 1):
        primes = support(m)
        if len(primes) != 2 or primes[0] * primes[1] != m:
            continue
        candidates += 1
        k = m * m
        n = rank(k)
        if witnesses[n] >= k:
            assert witnesses[n] == k
            assert all(rank(t) != n for t in range(1, k))
            found.append((n, k))
    assert found == [(14, 36)]
    for line in (root / "large-witnesses.txt").read_text().splitlines():
        words = line.split()
        k, n, smaller = int(words[1]) + 1, int(words[3]), int(words[5])
        assert smaller < k and rank(k) == n == rank(smaller)
    print(f"Verified 1519 ranks, {candidates} semiprime squares, and 19 larger exclusions.")


if __name__ == "__main__":
    main()
