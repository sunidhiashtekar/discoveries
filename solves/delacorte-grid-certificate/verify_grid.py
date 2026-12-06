"""Independently recompute the Delacorte cost of the layout in the Lean certificate."""
from itertools import combinations
from math import gcd
from pathlib import Path
import re


def read_array(source, name):
    pattern = rf"private def {name} : Array ℕ :=\s*#\[([^\]]+)\]"
    match = re.search(pattern, source)
    if match is None:
        raise ValueError(f"Missing array {name} in the Lean certificate")
    return [int(value.strip()) for value in match.group(1).split(",")]


def main():
    source = Path(__file__).with_name("DelacorteCertificate.lean").read_text()
    grid = read_array(source, "archiveGrid")
    inverse = read_array(source, "archiveInverse")
    side = 11
    if sorted(grid) != list(range(1, side * side + 1)):
        raise ValueError("The layout must contain each label from 1 to 121 exactly once")
    if len(inverse) != len(grid) or any(inverse[n - 1] != i for i, n in enumerate(grid)):
        raise ValueError("The inverse array does not index the given layout")
    score = 0
    for (a, first), (b, second) in combinations(enumerate(grid), 2):
        row_a, col_a = divmod(a, side)
        row_b, col_b = divmod(b, side)
        distance_squared = (row_a - row_b) ** 2 + (col_a - col_b) ** 2
        score += gcd(first, second) * distance_squared
    if score != 429647:
        raise ValueError(f"Unexpected score {score}")
    print(f"121 distinct labels; cost {score}; {score - 429467} above the conjectured minimum.")


if __name__ == "__main__":
    main()
