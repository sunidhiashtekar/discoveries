"""Verify strict local maximality in the normalized diagonal pivot chart."""
import gzip
import json
from pathlib import Path
import sys

from flint import arb, arb_mat, ctx, fmpq

from algebraic_replay import F, check, read_entries

base = Path(__file__).parent
path = base / "algebraic-matrix.json.gz"


def verify(row_order, column_order):
    P, M, lo, den = read_entries(path)
    with gzip.open(base / "algebraic-tangent.json.gz", "rt") as file:
        data = json.load(file)
    V = [[F([int(c) for c in e["n"]]) / int(e["d"]) for e in row] for row in data]
    assert V[0][0] == 0 and V[4][0] == 1
    ctx.prec = 2500
    root = arb(fmpq(lo, den)).union(arb(fmpq(lo + 1, den)))

    def ball(f):
        t = arb(0)
        for c in reversed(f.coeffs()):
            t = t * root + arb(c)
        return t

    M = [[M[r][c] for c in column_order] for r in row_order]
    V = [[V[r][c] for c in column_order] for r in row_order]
    values = [[ball(v) for v in row] for row in M]
    signs = []
    for k in range(5):
        p = values[k][k]
        assert p > 0 or p < 0
        signs.append(1 if p > 0 else -1)
        for i in range(k + 1, 5):
            for j in range(k + 1, 5):
                values[i][j] -= values[i][k] * values[k][j] / p
    M = [[s * x for x in row] for s, row in zip(signs, M)]
    V = [[s * x for x in row] for s, row in zip(signs, V)]
    zrow, zcol = row_order.index(4), column_order.index(0)
    assert signs[zrow] * V[zrow][zcol] == 1

    coords = [(i, j) for i in range(5) for j in range(5) if i or j]
    # Gradients are covectors on all 24 free coordinates. The second
    # derivatives are along the straight line with initial direction V.
    grad = [[[arb(int((i, j) == ij)) for ij in coords] for j in range(5)] for i in range(5)]
    hess = [[arb(0) for _ in range(5)] for _ in range(5)]
    chart, second = [], []
    for k in range(5):
        p, dp = M[k][k], V[k][k]
        bp, bdp = ball(p), ball(dp)
        for i in range(k, 5):
            for j in range(k, 5):
                if (i, j) == (k, k):
                    continue
                a = M[i][j]
                if a != p and a != -p:
                    continue
                sg = 1 if a == p else -1
                assert dp == sg * V[i][j]
                chart.append([x - sg * y for x, y in zip(grad[k][k], grad[i][j])])
                second.append(hess[k][k] - sg * hess[i][j])
        if k == 4:
            assert p == F([0, 1]) and not dp
            break
        gcd, inverse, _ = p.xgcd(P)
        assert gcd == 1
        for i in range(k + 1, 5):
            ratio = M[i][k] * inverse % P
            dratio = (V[i][k] - ratio * dp) * inverse % P
            br, bdr = ball(ratio), ball(dratio)
            grad_ratio = [(x - br * y) / bp for x, y in zip(grad[i][k], grad[k][k])]
            d2ratio = (hess[i][k] - br * hess[k][k] - 2 * bdr * bdp) / bp
            for j in range(k + 1, 5):
                m, dm = M[k][j], V[k][j]
                bm, bdm = ball(m), ball(dm)
                M[i][j] -= ratio * m % P
                V[i][j] -= (dratio * m + ratio * dm) % P
                grad[i][j] = [v - u * bm - br * w for v, u, w
                              in zip(grad[i][j], grad_ratio, grad[k][j])]
                hess[i][j] -= d2ratio * bm + 2 * bdr * bdm + br * hess[k][j]

    assert len(chart) == 23
    chart.append([arb(signs[zrow] * int(ij == (zrow, zcol))) for ij in coords])
    second.append(arb(0))
    jacobian = arb_mat(chart)
    assert not jacobian.det().contains(0)
    weights = jacobian.transpose().solve(arb_mat([[v] for v in grad[4][4]]))
    # Exact tangent identities force weights[23] = 0. All other directions
    # are strictly decreasing on the feasible side of the chart.
    assert all(weights[i, 0] < -fmpq(1, 100) for i in range(23))
    curvature = hess[4][4] - sum(weights[i, 0] * u for i, u in enumerate(second))
    assert curvature < 0
    print("All 23 feasible slack derivatives are less than -0.01.")
    print("Curvature in the free coordinate:", curvature.str(10))


def possible_orders():
    _, M, lo, den = read_entries(path)
    ctx.prec = 2500
    g = arb(fmpq(lo, den)).union(arb(fmpq(lo + 1, den)))
    def ev(f):
        value = arb(0)
        for c in reversed(f.coeffs()):
            value = value * g + arb(c)
        return value
    best = []
    counts = [0] * 5
    def visit(a, rows, cols, rp, cp):
        n = len(rows)
        for i, row in enumerate(rows):
            for j, col in enumerate(cols):
                pivot = a[i][j]
                if any(abs(e) > abs(pivot) for r in a for e in r):
                    continue
                counts[5 - n] += 1
                assert not pivot.contains(0)
                if n == 1:
                    if not abs(pivot) < g:
                        best.append((rp + [row], cp + [col]))
                    continue
                assert abs(pivot) < g
                ii = [k for k in range(n) if k != i]
                jj = [k for k in range(n) if k != j]
                sub = [[a[u][v] - a[u][j] * a[i][v] / pivot for v in jj] for u in ii]
                visit(sub, [rows[u] for u in ii], [cols[v] for v in jj], rp + [row], cp + [col])
    visit([[ev(v) for v in row] for row in M], list(range(5)), list(range(5)), [], [])
    print("Possible pivot prefixes by depth:", counts)
    assert len(best) == 4
    return best


if __name__ == "__main__":
    check(path, Path(sys.argv[1]))
    for rows, cols in possible_orders():
        assert rows[:3] == cols[:3] == [0, 1, 2]
        print("Checking order", rows, cols, flush=True)
        verify(rows, cols)
