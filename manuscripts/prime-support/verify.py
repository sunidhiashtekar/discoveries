"""Exact arithmetic for the finite ranges in the A380483 proof."""
from fractions import Fraction as Q
from math import gcd, isqrt


def log_bounds(n, terms=160):
    """Bound log(n) by the atanh series with a geometric tail."""
    z = Q(n - 1, n + 1)
    partial = sum(2 * z ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    remainder = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return partial, partial + remainder


def dyadic_certificates():
    l2, u2 = log_bounds(2)
    l3, u3 = log_bounds(3)
    assert Q(2, 3) < l2 < u2 < 1 < l3 < u3 < Q(11, 10)
    lower, upper = l3 / u2, u3 / l2
    x = (lower + upper) / 2
    p0, p1, q0, q1 = 0, 1, 1, 0
    certificates = []
    for i in range(4, 90):
        t = 2**i
        while q1 < 6 * t:
            z = x.numerator // x.denominator
            p0, p1 = p1, z * p1 + p0
            q0, q1 = q1, z * q1 + q0
            x = 1 / (x - z)
        assert 6 * t <= q1 <= 8 * t * t
        assert gcd(p1, q1) == 1
        approx = Q(p1, q1)
        assert approx - Q(1, q1**2) < lower < upper < approx + Q(1, q1**2)
        certificates.append((i, p1, q1))
    return certificates


def smooth(limit):
    vals = []
    a = 1
    while a <= limit:
        b = a
        while b <= limit:
            vals.append(b)
            b *= 3
        a *= 2
    return sorted(vals)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def finite_part():
    # exp(16)<9,000,000, so the tested intervals overlap the analytic range.
    # This bound also follows from the geometric upper bound on exp(1) below.
    from math import factorial
    eu = sum(Q(1, factorial(k)) for k in range(12)) + Q(13, 12 * factorial(12))
    assert eu**16 < 9_000_000
    s = smooth(108_000_000)
    verified = []
    for j, (lo, hi) in enumerate(zip(s, s[1:]), 1):
        n = j + 5
        if lo >= 54_000_000:
            break
        if n < 30:
            continue
        start = max(7, (lo + 5) // 6)
        witness = next((p for p in range(start, (hi - 1) // 6 + 1) if prime(p)), None)
        if n == 30:
            assert witness is None
        else:
            assert witness is not None
            verified.append(n)
    assert verified == list(range(31, verified[-1] + 1))
    for p in (2, 3, 5):
        basis = {2, 3, p}
        def supported(k):
            for v in basis:
                while k % v == 0:
                    k //= v
            return k == 1
        assert sum(supported(k) for k in range(1, 6 * p + 1)) != 30
    return verified[-1]


if __name__ == "__main__":
    rows = dyadic_certificates()
    print(f"Checked {len(rows)} dyadic intervals from 2^4 to 2^90; "
          f"{len(set((p,q) for _,p,q in rows))} distinct rational approximants.")
    print(f"Verified rank 30 is absent and all low intervals for ranks 31..{finite_part()} are occupied.")
