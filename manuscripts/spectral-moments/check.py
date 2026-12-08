"""Exhaust the Bernoulli row masks for half-band projections on two finite cycles."""
from collections import Counter
from fractions import Fraction
from math import cos, isclose, pi


def identity_word_counts():
    words = Counter({"": 1})
    counts = []
    for letter in "UV" * 4:
        expanded = words.copy()
        for word, count in words.items():
            reduced = word[:-1] if word.endswith(letter) else word + letter
            expanded[reduced] += count
        words = expanded
        if letter == "V":
            counts.append(words[""])
    assert counts == [1, 3, 10, 35] and words["UVUVUVUV"] == 1
    return counts


def check_cycle(n):
    assert n % 4 == 2
    q = n // 4
    projection = [[sum(cos(2*pi*k*(i-j)/n) for k in range(-q, q+1))/n
                   for j in range(n)] for i in range(n)]
    total = 0.0
    for mask in range(1 << n):
        sites = [i for i in range(n) if mask & (1 << i)]
        # For a real symmetric block B, tr(B^4) equals the squared Frobenius norm of B^2.
        total += sum(sum(projection[i][k]*projection[k][j] for k in sites)**2
                     for i in sites for j in sites)
    ambient_moment = total / (n * 2**n)
    crossing = sum(projection[0][r]**4 for r in range(1, n))
    prediction = (35 + 16*crossing) / 256
    assert isclose(ambient_moment, prediction, abs_tol=2e-13, rel_tol=0.0)
    print(f"n={n}, masks={2**n}, ambient fourth moment={ambient_moment:.12f}")


if __name__ == "__main__":
    print("Identity-word counts:", identity_word_counts())
    for size in (6, 10):
        check_cycle(size)
    difference = Fraction(53, 192) - Fraction(35, 128)
    assert difference == Fraction(1, 384)
    print("Limiting row fourth moment: 53/192. Arcsine difference:", difference)
