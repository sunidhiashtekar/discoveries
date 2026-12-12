"""Check the stored A248035 witnesses independently using trial division."""
import gzip
from functools import cache
from pathlib import Path
from math import isqrt


@cache
def totient(n):
    result = n
    p = 2
    while p * p <= n:
        if n % p == 0:
            result -= result // p
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    return result - result // n if n > 1 else result


def verify(path, complete_range=False):
    indices = set()
    with gzip.open(path, 'rt') as stream:
        previous = 0
        for line in stream:
            n, m = map(int, line.split())
            assert previous < n and m > 0
            if complete_range:
                assert n == previous + 1
            assert (m <= n * n) == (n != 33), (n, m)
            assert (totient(n)**2 + totient(m)**2) % (n + m) == 0, (n, m)
            previous = n
            indices.add(n)
        if complete_range:
            assert previous == 100000
    return indices


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    verify(root / 'witnesses-through-100000.tsv.gz', complete_range=True)
    extra = root / 'safe-prime-witnesses.tsv.gz'
    verified = verify(extra)
    limit = 1_000_000
    primes = bytearray([1]) * (limit + 1)
    primes[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if primes[p]:
            primes[p*p::p] = bytes((limit-p*p)//p + 1)
    expected = set()
    for n in range(100001, limit + 1):
        p = n if n % 2 else n // 2
        if primes[p] and primes[(p-1)//2]:
            expected.add(n)
    assert len(expected) == 5732 and expected - verified == {482254}
    assert verified <= expected
    print('All stored witnesses passed independent trial-division checks.')
