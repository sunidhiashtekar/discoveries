"""Finite exact checks for the terminal-band theorem. Python 3.10+."""

from fractions import Fraction
from itertools import combinations, permutations
from math import prod


def permanent(rows, columns, weights):
    """Assign the next row to each unused column, summing partial weights."""
    sums = [0] * (1 << len(columns))
    sums[0] = 1
    for mask in range(len(sums) - 1):
        row = rows[mask.bit_count()]
        for bit, column in enumerate(columns):
            if not mask & (1 << bit):
                sums[mask | (1 << bit)] += sums[mask] * weights[abs(row - column)]
    return sums[-1]


def check_order(n):
    indices = tuple(range(n))
    total = permanent(indices, indices, indices)
    scores = [0] * n
    direct = 0
    for assignment in permutations(indices):
        distances = [abs(i - j) for i, j in enumerate(assignment)]
        weight = prod(distances)
        if weight:
            direct += weight
            for d in distances:
                scores[d] += weight
    assert direct == total and sum(scores) == n * total
    cofactors = {}
    via_minors = [0] * n
    for i in indices:
        for j in indices:
            rows = tuple(r for r in indices if r != i)
            cols = tuple(c for c in indices if c != j)
            cofactors[i, j] = permanent(rows, cols, indices)
            via_minors[abs(i-j)] += abs(i-j) * cofactors[i, j]
    assert scores == via_minors and scores[-2] > scores[-1]
    if n >= 5:
        for row_pair in combinations(indices, 2):
            for column_pair in combinations(indices, 2):
                rows = tuple(r for r in indices if r not in row_pair)
                cols = tuple(c for c in indices if c not in column_pair)
                minor = permanent(rows, cols, indices)
                smallest_parent = min(cofactors[i, j] for i in row_pair for j in column_pair)
                assert minor * (n-2)*(n-3)*(n-4) <= 24*(n-1)*smallest_parent
    for profile in permutations(indices[1:]):
        value = permanent(indices, indices, (0, *profile))
        assert value >= total
    return total


if __name__ == "__main__":
    assert [check_order(n) for n in range(3, 8)] == [4, 64, 1152, 34372, 1335008]
    for n in range(48, 10001):
        k = 1 + n // 30
        change = Fraction(24*(n-1)**2, (n-2)*(n-3)*(n-4))
        assert (k-1)*(change + (1+change)/(n-k)) < 1
    print("All profiles at orders 3–7, double deletions at 5–7, and the exact width criterion at 48–10000 passed.")
