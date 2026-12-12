"""Check coordinate-deletion profiles for uniform hypergraphs on five vertices."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import gcd


def rational_rank(vectors):
    """Fraction-free elimination on integer rows, preserving rank over Q."""
    pivots = {}
    for vector in vectors:
        row = list(vector)
        for col in range(len(row)):
            value = row[col]
            if not value:
                continue
            if col not in pivots:
                pivots[col] = row
                break
            pivot = pivots[col]
            scale = pivot[col]
            row = [scale * a - value * b for a, b in zip(row, pivot)]
            common = gcd(*row)
            if common:
                row = [a // common for a in row]
    return len(pivots)


def mobius(values, n):
    result = list(values)
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                result[mask] -= result[mask ^ bit]
    return result


def check_uniform(n, edge_size):
    edges = [sum(1 << v for v in edge) for edge in combinations(range(n), edge_size)]
    vectors = [tuple((edge >> j) & 1 for j in range(n)) for edge in edges]
    surviving = [sum(1 << j for j, edge in enumerate(edges) if edge & u == edge)
                 for u in range(1 << n)]

    @cache
    def rank(h):
        return rational_rank(row for j, row in enumerate(vectors) if h & (1 << j))

    positive = 0
    for h in range(1 << len(edges)):
        profile = [rank(h & sub) for sub in surviving]
        coefficients = mobius(profile, n)
        independent = rank(h) == h.bit_count()
        assert (min(coefficients) >= 0) == independent
        if independent:
            assert [u for u, count in enumerate(coefficients) if count] == sorted(
                edge for j, edge in enumerate(edges) if h & (1 << j))
            assert max(coefficients) <= 1
            positive += 1
    return 1 << len(edges), positive


def main():
    for size in (2, 3):
        total, count = check_uniform(5, size)
        print(f"Uniformity {size}: {count} of {total} labeled systems have coverage losses")
    cycle = [(1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 1), (1, 0, 0, 1)]
    profile = [rational_rank(v for v in cycle if all(not x or u & (1 << j)
                                                     for j, x in enumerate(v)))
               for u in range(16)]
    assert profile[-1] == 3 and mobius(profile, 4)[-1] == -1
    print("Four-cycle: rank 3, four degree-two coefficients of 1, top coefficient -1")
    # ab, cd, ace, bdf. The latter product strictly contains the former.
    exponents = [tuple(int(letter in word) for letter in "abcdef")
                 for word in ("ab", "cd", "ace", "bdf")]
    assert rational_rank(exponents) == 4
    old = [a + b for a, b in zip(*exponents[:2])]
    new = [a + b for a, b in zip(*exponents[2:])]
    assert old != new and all(a <= b for a, b in zip(old, new))
    for degree in range(9):
        products = {tuple(sum(exponents[i][j] for i in indices) for j in range(6))
                    for indices in combinations_with_replacement(range(4), degree)}
        minimal = [a for a in products if not any(
            b != a and all(bj <= aj for bj, aj in zip(b, a)) for b in products)]
        assert len(minimal) == (degree + 1) ** 2
    print("Nonuniform ideal: rank 4, and fiber dimensions (n+1)^2 through degree 8")


if __name__ == "__main__":
    main()
