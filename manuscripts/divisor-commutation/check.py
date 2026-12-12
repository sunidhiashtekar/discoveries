"""Check the factorization certificates and both examples using trial division."""

from math import prod


def factors(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            n //= d
            result[d] = result.get(d, 0) + 1
        d += 1
    if n > 1:
        result[n] = 1
    return result


def sigma(n):
    return prod((p ** (e + 1) - 1) // (p - 1) for p, e in factors(n).items())


def counts(n):
    exponents = list(factors(n).values())
    return prod(e + 1 for e in exponents), len(exponents), sum(exponents)


def check():
    cases = [
        (172480, {2: 4, 3: 3, 7: 2, 19: 1, 127: 1}, 3037, [31]),
        (160380, {2: 4, 3: 2, 7: 3, 1093: 1}, 8329, [5, 17]),
    ]
    for a, certificate, p, residual_primes in cases:
        assert sorted(factors(a).values()) == [1, 1, 2, 6]
        assert factors(98 * sigma(a)) == certificate
        assert factors(p) == {p: 1} and a % p
        assert (p + 1) == 98 * prod(residual_primes)
        assert factors((p + 1) // 98) == {q: 1 for q in residual_primes}
        assert set(residual_primes).isdisjoint(certificate)
        n = a * p
        assert counts(n) == (168, 5, 11)
        assert counts(sigma(n)) == tuple(map(sigma, counts(n))) == (480, 6, 12)
        print(f"n = {n:,}, sigma(n) = {sigma(n):,}: all three equalities hold.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
