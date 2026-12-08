"""Exact tests for coordinate-preserving normal forms. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def monomial(exponents, point):
    return prod(x ** e for x, e in zip(point, exponents))


def value_gradient(poly, point):
    value = Q(0)
    gradient = [Q(0)] * len(point)
    for exponents, coefficient in poly.items():
        term = coefficient * monomial(exponents, point)
        value += term
        for i, e in enumerate(exponents):
            if e:
                powers = list(exponents)
                powers[i] -= 1
                gradient[i] += coefficient * e * monomial(powers, point)
    return value, gradient


def determinant(matrix):
    if not matrix:
        return Q(1)
    return sum((-1)**j * a * determinant([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, a in enumerate(matrix[0]))


def check_jacobian(poly, point, moving):
    n = len(point)
    available = set(range(n)).difference(moving)
    matrix = [[Q(i == j) for j in range(n)] for i in range(n)]

    def restriction():
        return {e: c for e, c in poly.items()
                if all(not power or j in available for j, power in enumerate(e))}

    previous = restriction()
    base, _ = value_gradient(previous, point)
    for i in moving:
        p, dp = value_gradient(previous, point)
        available.add(i)
        current = restriction()
        # Integral of (h_j-h_{j-1}) dt/t, before dividing by h_{j-1}.
        numerator = {e: Q(c, e[i]) for e, c in current.items() if e[i]}
        a, da = value_gradient(numerator, point)
        # d log X_i / d log x_j = delta_ij + x_j partial_j (a/p).
        for j in range(n):
            matrix[i][j] += point[j] * (da[j] * p - a * dp[j]) / p**2
        previous = current
    assert base * determinant(matrix) == value_gradient(poly, point)[0]


def independence_number(vertices, edges):
    if not vertices:
        return 0
    v = min(vertices)
    rest = vertices - {v}
    neighbors = {j for j in rest if tuple(sorted((v, j))) in edges}
    return max(independence_number(rest, edges),
               1 + independence_number(rest - neighbors, edges))


def main():
    graph_count = 0
    n = 5
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = {pair for k, pair in enumerate(pairs) if mask & (1 << k)}
        # h=1+sum x_i x_j has positive coefficients. Its restriction is
        # constant iff evaluation at the 0/1 point of the fixed face gives 1.
        optimum = min(n - sum(bits) for bits in product((0, 1), repeat=n)
                      if 1 + sum(bits[i]*bits[j] for i, j in edges) == 1)
        assert optimum == n - independence_number(set(range(n)), edges)
        graph_count += 1
    poly = {(0,0,0): 3, (1,0,0): 1, (0,2,0): -1, (1,1,1): 3,
            (2,0,1): -2, (0,1,2): 2, (3,1,0): 1}
    checks = 0
    for size in range(4):
        for moving in permutations(range(3), size):
            for point in product((Q(-1,4), Q(0), Q(1,3)), repeat=3):
                check_jacobian(poly, point, moving)
                checks += 1
    print(f"Verified {graph_count} labeled graphs and {checks} exact logarithmic Jacobians.")


if __name__ == "__main__":
    main()
