"""Count band permutations certified against the exact identity permanent by AM-GM."""
from itertools import permutations
from math import factorial, isqrt, prod
import sys


def primes(count):
    result = []
    n = 2
    while len(result) < count:
        if all(n % k for k in range(2, isqrt(n) + 1)):
            result.append(n)
        n += 1
    return result


def permanent(bands):
    n = len(bands)
    values = [0] * (1 << n)
    values[0] = 1
    for mask in range(1, 1 << n):
        row = mask.bit_count() - 1
        remaining = mask
        total = 0
        while remaining:
            bit = remaining & -remaining
            col = bit.bit_length() - 1
            total += values[mask ^ bit] * bands[abs(row - col)]
            remaining -= bit
        values[mask] = total
    return values[-1]


def derangements(n):
    prev, curr = 1, 0
    for k in range(2, n + 1):
        prev, curr = curr, (k - 1) * (prev + curr)
    return curr


def count(n, depth):
    weights = primes(n - 1)
    base = permanent([0] + weights)
    k = derangements(n)
    assert permanent([0] + [1] * (n - 1)) == k
    cutoff = base ** (n - 1)
    powers = {p: [p ** (2 * j) for j in range(n)] for p in weights}

    def bound(seq):
        return prod(powers[p][j] for j, p in enumerate(reversed(seq), 1))

    def visit(remaining, partial, steps):
        ways = factorial(len(remaining))
        if partial * bound(remaining) >= cutoff:
            return ways, 0
        if partial * bound(remaining[::-1]) < cutoff:
            return 0, ways
        if not steps:
            return 0, 0
        yes = no = 0
        for i, p in enumerate(remaining):
            a, b = visit(remaining[:i] + remaining[i+1:],
                         partial * powers[p][len(remaining)], steps - 1)
            yes += a
            no += b
        return yes, no

    scale = k ** (n - 1)
    yes, no = visit(weights, scale, depth)
    if n <= 8:
        hits = 0
        for order in permutations(weights):
            product = permanent([0] + list(order))
            assert product ** (n - 1) >= scale * bound(order)
            hits += scale * bound(order) >= cutoff
        assert yes <= hits <= factorial(n-1) - no
    return n, base, yes, no, factorial(n-1) - yes - no


if __name__ == '__main__':
    print('order identity_permanent certified below_threshold unclassified', flush=True)
    for arg in sys.argv[1:]:
        n, depth = map(int, arg.split('/'))
        print(*count(n, depth), flush=True)
