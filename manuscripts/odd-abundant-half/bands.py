"""Certify intervals of proper-divisor sums in a cofactor census."""
import heapq
import sys
from fractions import Fraction
from itertools import groupby
from math import isqrt


def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if d * d != n]


def central_band(ds):
    intervals = [(0, 0)]
    for d in ds:
        shifted = ((lo + d, hi + d) for lo, hi in intervals)
        merged = []
        for lo, hi in heapq.merge(intervals, shifted):
            if merged and lo <= merged[-1][1] + 1:
                merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
            else:
                merged.append((lo, hi))
        intervals = merged
    total = sum(ds)
    for lo, hi in intervals:
        if 2 * lo <= total <= 2 * hi:
            assert lo + hi == total
            return lo
    raise ValueError('Central gap in the cofactor')


def check(rows):
    worst = Fraction(0)
    witness = None
    count = bases = 0
    previous = 0
    max_n = 0
    for m, triples in groupby(rows, key=lambda t: t[0]):
        assert m > previous and m % 2 == 1
        previous = m
        bases += 1
        ds = divisors(m)
        S = sum(ds)
        a = central_band(ds[:-1])
        assert 4 <= 2 * m - S and 4 * a + 6 <= m
        for _, p, e in triples:
            assert p >= 7 and m % p and e >= 1
            assert all(p % d for d in range(2, isqrt(p) + 1))
            n = m * p**e
            G = (p**(e+1) - 1) // (p-1)
            assert S * G > 2 * n
            max_n = max(max_n, n)
            if a * G * worst.denominator > worst.numerator * n:
                worst = Fraction(a * G, n)
                witness = m, p, e, a
            count += 1
    return count, bases, max_n, worst, witness


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without optimization.')
    rows = (tuple(map(int, line.split())) for line in sys.stdin)
    print(*check(rows))
