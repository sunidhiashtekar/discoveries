"""Verify the repunit record and a lower bound for the next record, offline."""
import gzip
import json
from functools import cache
from math import gcd, isqrt, lcm, prod
from pathlib import Path

from flint import fmpz
from block_product import progression_gcd

ROOT = Path(__file__).resolve().parent
LIMIT = 100_000_000
LAST = 960


@cache
def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if n // d != d]


@cache
def cyclotomic(d):
    denominator = prod(cyclotomic(v) for v in divisors(d) if v < d)
    quotient, remainder = divmod(10**d - 1, denominator)
    assert remainder == 0
    return quotient


@cache
def proven_prime(value):
    return bool(fmpz(value).is_prime())


def verify_stride(c, d, witnesses):
    assert c > 1 and c % 2 and pow(10, d, c) == 1
    for q in divisors(d):
        if proven_prime(q):
            assert gcd(pow(10, d // q, c) - 1, c) == 1
    stride = lcm(2, d)
    for q, exponent, a in witnesses:
        assert exponent >= 1 and proven_prime(q) and (c - 1) % q**exponent == 0
        assert pow(fmpz(a), c - 1, c) == 1
        assert gcd(int(pow(fmpz(a), (c - 1) // q, c)) - 1, c) == 1
        stride = lcm(stride, q**exponent)
    return stride


def factor_cap(c, stride, cutoff):
    first = ((cutoff - 1) // stride + 1) * stride + 1
    product = 1
    count = 0
    while product * (first + count * stride) <= c:
        product *= first + count * stride
        count += 1
    assert count > 0
    return count


def exact_factor_list(n, count):
    rows = [tuple(map(int, row.split())) for row in
            (ROOT / f'factors-{n}.txt').read_text().splitlines()]
    assert len(rows) == len({p for p, _ in rows}) == count
    assert all(e > 0 and proven_prime(p) for p, e in rows)
    assert prod(p**e for p, e in rows) == (10**n - 1) // 9


def main():
    entries = json.loads(gzip.decompress((ROOT / 'components.json.gz').read_bytes()))
    assert set(map(int, entries)) == set(range(2, LAST + 1))
    residuals = {int(item[0]) for row in entries.values() for item in row['other']}
    primorial = fmpz.primorial_ui(LIMIT)
    assert all(c > 1 for c in residuals)
    group = fmpz(1)
    for c in sorted(residuals):
        group *= c
    assert primorial.gcd(group) == 1
    print('All residuals are coprime to the product of primes through', LIMIT, flush=True)

    bounds = {}
    for d in range(2, LAST + 1):
        row = entries[str(d)]
        primes = {int(p) for p in row['prime']}
        assert all(proven_prime(p) for p in primes)
        rest = cyclotomic(d)
        upper = 0
        blocks = []
        for raw, witnesses, end in row['other']:
            c = int(raw)
            stride = verify_stride(c, d, witnesses)
            if end > LIMIT:
                assert progression_gcd(c, stride, LIMIT, end) == 1
            upper += factor_cap(c, stride, max(LIMIT, end))
            blocks.append(c)
        for factor in sorted(primes) + blocks:
            assert rest % factor == 0
            while rest % factor == 0:
                rest //= factor
        assert rest == 1
        bounds[d] = primes, upper
        if d % 50 == 0:
            print('Checked components through order', d, flush=True)

    records = []
    current = -1
    for n in range(1, LAST + 1):
        known = set()
        extra = 0
        for d in divisors(n):
            if d > 1:
                primes, upper = bounds[d]
                known.update(primes)
                extra += upper
        if len(known) > current:
            assert extra == 0, ('unresolved record score', n)
            current = len(known)
            records.append((n, current))
        assert len(known) + extra <= current, ('unresolved record index', n)
    assert len(records) == 24 and records[-2:] == [(660, 63), (840, 73)]
    exact_factor_list(1260, 94)
    exact_factor_list(1980, 106)
    print('Strict records:', records)
    print('Record 25 lies between', LAST + 1, 'and 1260 inclusive.')
    print('The 1980-digit repunit has 106 distinct prime factors.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without optimization so the certificate checks are enabled.')
    main()
