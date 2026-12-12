"""Exact induced character of AGL(2,4) in the signed left-coset basis."""
from collections import Counter
from itertools import product


def mul(x, y):
    # Multiplication modulo t^2+t+1, with t represented by binary 10.
    return (x if y & 1 else 0) ^ (((x << 1) ^ (7 if x & 2 else 0)) if y & 2 else 0)


def compose(g, h):
    a, b, c, d, x, y = g
    e, f, k, l, u, v = h
    return (mul(a, e) ^ mul(b, k), mul(a, f) ^ mul(b, l),
            mul(c, e) ^ mul(d, k), mul(c, f) ^ mul(d, l),
            x ^ mul(a, u) ^ mul(b, v), y ^ mul(c, u) ^ mul(d, v))


def sign(p):
    # Field trace of y+b is the coefficient of t.
    return -1 if (p[5] ^ p[1]) & 2 else 1


def main():
    group = [g for g in product(range(4), repeat=6)
             if mul(g[0], g[3]) != mul(g[1], g[2])]
    sylow = [g for g in group if g[0] == g[3] == 1 and g[2] == 0]
    assert len(group) == 2880 and len(sylow) == 64
    assert all(sign(compose(p, q)) == sign(p) * sign(q) for p in sylow for q in sylow)
    reps = []
    coordinates = {}
    for g in group:
        if g in coordinates:
            continue
        i = len(reps)
        reps.append(g)
        for p in sylow:
            h = compose(g, p)
            assert h not in coordinates
            coordinates[h] = (i, sign(p))
    assert len(reps) == 45 and set(coordinates) == set(group)
    histogram = Counter()
    for g in group:
        images = [coordinates[compose(g, r)] for r in reps]
        assert len({j for j, _ in images}) == 45
        histogram[sum(s for i, (j, s) in enumerate(images) if i == j)] += 1
    assert sum(n * c * c for c, n in histogram.items()) == len(group)
    assert compose((1, 1, 0, 1, 0, 0), (1, 0, 0, 1, 0, 1)) != compose(
        (1, 0, 0, 1, 0, 1), (1, 1, 0, 1, 0, 0))
    print('order', len(group), 'Sylow order', len(sylow), 'dimension', len(reps))
    print('trace multiplicities', sorted(histogram.items()))
    print('squared character sum', sum(n * c * c for c, n in histogram.items()))


if __name__ == '__main__':
    main()
