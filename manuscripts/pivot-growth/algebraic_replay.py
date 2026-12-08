"""Check the algebraic witness using exact field arithmetic and outward-rounded balls."""
import ast
import gzip
import json
from pathlib import Path
import sys

from flint import arb, ctx, fmpq, fmpq_poly

F = fmpq_poly


def read_entries(path):
    with gzip.open(path, "rt") as file:
        data = json.load(file)
    matrix = [[F([int(c) for c in entry["n"]]) / int(entry["d"])
               for entry in row] for row in data["matrix"]]
    return F(data["coefficients"]), matrix, int(data["lo"]), int(data["den"])


def check(path, statement):
    polynomial, matrix, numerator, denominator = read_entries(path)
    upstream = statement.read_text().split("def coefficients : List ℤ :=")[1]
    coefficients = ast.literal_eval(upstream.split("noncomputable def")[0].strip())
    assert polynomial == F(coefficients)
    left = fmpq(numerator, denominator)
    right = fmpq(numerator + 1, denominator)
    assert 4 < left < right < 5 and polynomial(left) < 0 < polynomial(right)
    ctx.prec = 2500
    root = arb(left).union(arb(right))

    def sign(element):
        if not element:
            return 0
        ball = arb(0)
        for coefficient in reversed(element.coeffs()):
            ball = ball * root + arb(coefficient)
        if ball > 0:
            return 1
        if ball < 0:
            return -1
        raise ArithmeticError("insufficient precision to separate a sign")

    assert len(matrix) == 5 and all(len(r) == 5 for r in matrix)
    assert matrix[0][0] == 1
    variable = F([0, 1])
    for k in range(5):
        pivot = matrix[k][k]
        assert sign(pivot) > 0
        equalities = 0
        for i in range(k, 5):
            for j in range(k, 5):
                lower, upper = sign(pivot + matrix[i][j]), sign(pivot - matrix[i][j])
                assert lower >= 0 and upper >= 0
                equalities += lower * upper == 0
        assert sign(variable - pivot) >= 0
        print(f"Stage {k + 1}: verified {equalities} entries tied for the maximum.", flush=True)
        if k == 4:
            assert pivot == variable
        else:
            gcd, inverse, _ = pivot.xgcd(polynomial)
            assert gcd == 1 and (pivot * inverse) % polynomial == 1
            for i in range(k + 1, 5):
                multiplier = matrix[i][k] * inverse % polynomial
                for j in range(k + 1, 5):
                    matrix[i][j] -= multiplier * matrix[k][j] % polynomial
    print("The fifth pivot is exactly the isolated root of the upstream polynomial.")


if __name__ == "__main__":
    check(Path(__file__).with_name("algebraic-matrix.json.gz"), Path(sys.argv[1]))
