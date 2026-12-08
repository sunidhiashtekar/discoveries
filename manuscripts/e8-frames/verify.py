"""Verify the parity witness and the conventional coset frames with integer arithmetic."""
import ast
import re
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import argparse


def table(source, name):
    match = re.search(r"^def " + name + r"\s*:[^\n]+:=\s*(!\[.*?\]\])", source, re.M | re.S)
    if not match:
        raise ValueError(f"Could not locate {name} in the proof")
    return ast.literal_eval(match[1].replace("!", ""))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def coset_key(doubled):
    # x and y are equivalent iff 2x-2y is all 0 or all 2 mod 4,
    # and its coordinate sum is divisible by 8.
    residues = tuple(t % 4 for t in doubled)
    switched = tuple((t + 2) % 4 for t in residues)
    return min(residues, switched), sum(doubled) % 8


def shell(norm):
    # Use doubled coordinates to represent both halves of the lattice.
    for magnitudes in ((4,), (2, 2, 2, 2)) if norm == 4 else ((2, 2),):
        for indices in combinations(range(8), len(magnitudes)):
            for signs in product((-1, 1), repeat=len(indices)):
                coord = [0] * 8
                for i, val, sign in zip(indices, magnitudes, signs, strict=True):
                    coord[i] = val * sign
                yield tuple(coord)
    for i in range(8) if norm == 4 else (None,):
        for signs in product((-1, 1), repeat=8):
            coord = tuple((3 if j == i else 1) * s for j, s in enumerate(signs))
            if sum(coord) % 4 == 0:
                yield coord


def verify(path):
    source = path.read_text()
    rays, bases = table(source, "ray"), table(source, "basis")
    assert len(rays) == 36 and len(bases) == 11
    assert len({min(tuple(x), tuple(-t for t in x)) for x in rays}) == 36
    assert all(len(x) == 8 and sum(x) % 2 == 0 and dot(x, x) == 4 for x in rays)
    counts = Counter()
    cosets_in_basis = []
    for basis in bases:
        assert len(basis) == len(set(basis)) == 8 and all(0 <= i < 36 for i in basis)
        assert all(dot(rays[i], rays[j]) == 0 for i, j in combinations(basis, 2))
        counts.update(basis)
        cosets_in_basis.append(len({coset_key(tuple(2*t for t in rays[i])) for i in basis}))
    assert Counter(counts.values()) == {2: 28, 4: 8}
    root_shell, frame_shell = list(shell(2)), list(shell(4))
    root_bins, frame_bins = (Counter(map(coset_key, xs)) for xs in (root_shell, frame_shell))
    assert all(dot(x, x) == 8 for x in root_shell) and all(dot(x, x) == 16 for x in frame_shell)
    assert (len(set(root_shell)), len(set(frame_shell))) == (240, 2160)
    assert Counter(root_bins.values()) == {2: 120} and Counter(frame_bins.values()) == {16: 135}
    assert not root_bins.keys() & frame_bins.keys()
    print("240 roots in 120 classes; 2,160 norm-four vectors in 135 classes.")
    print("36 rays; 11 orthogonal bases; 28 rays occur twice and 8 four times.")
    print("Coset counts in the eleven bases:", *cosets_in_basis)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path, nargs="?", default=Path(__file__).resolve().parents[2]
                        / "solves/left-to-solve/proofs/mo-272816.lean")
    verify(parser.parse_args().proof)
