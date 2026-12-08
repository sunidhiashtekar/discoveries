"""Produce the finite intervals remaining after the character-sum inequality."""
from fractions import Fraction as F
from functools import cache
from math import isqrt, prod
from pathlib import Path
import argparse


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


PRIMES = [n for n in range(2, 2001) if prime(n)]


@cache
def fourier_factor(q):
    forbidden = min(4, q - 1)
    # Round 1 + sqrt((q-1)*forbidden/(q-forbidden)) upwards.
    scale = 1024
    numerator = scale**2 * (q - 1) * forbidden
    denominator = q - forbidden
    upper = isqrt(numerator // denominator)
    if upper**2 * denominator < numerator:
        upper += 1
    return F(scale + upper, scale)


def verify_large_range():
    # For q >= 97 the exact factor is at most 31/10, whose fourth power is < 97.
    assert F(4 * 96, 93) < F(21, 10)**2 and F(31, 10)**4 < 97
    fourth = prod(max(1, fourier_factor(q)**4 / q) for q in PRIMES if 2 < q < 97)
    assert fourth <= 4096**4
    # log(2)<7/10 follows from the first four terms of the exponential series.
    x = F(7, 10)
    assert 1 + x + x**2 / 2 + x**3 / 6 > 2
    assert 2**20 > F(27, 8) * 4096 * (1 + x * 81)
    assert F(9, 8)**4 < 2 and (1 + x * 82) / (1 + x * 81) < F(9, 8)
    assert F(1, 2**80) + 1 < F(9, 8)**2


def cover_band(bits, emit=None):
    low, high = 1 << bits, (1 << (bits + 1)) - 1
    upper_sqrt = isqrt(low + 1) + 1
    error = F(3, 2) * (1 + F(7, 10) * (bits + 1)) * upper_sqrt / low
    leaves = []
    pruned = 0

    def search(fixed, divisor, j):
        nonlocal pruned
        if divisor > high:
            if emit is not None:
                emit(("impossible",))
            return
        # Future prime factors are at least the successive unexamined primes.
        factors = list(fixed)
        minimal_product, idx = divisor, j
        while minimal_product * PRIMES[idx] <= high:
            minimal_product *= PRIMES[idx]
            factors.append(PRIMES[idx])
            idx += 1
        density_loss = [F(min(4, q - 1), q) for q in factors]
        norm = [fourier_factor(q) for q in factors]
        if j == 1 and len(factors) > len(fixed):
            # The first unknown odd prime may skip 3 and start at 5.
            density_loss[1] = F(4, 5)
            norm[1] = 5
        omitted = sum(density_loss[1:], F(0))
        amplification = F(1)
        for i in range(1, len(factors) + 1):
            if F(1, 2) - omitted > error * amplification:
                if emit is not None:
                    emit(("prune", PRIMES[j+1:idx+1], factors[1:i]))
                pruned += 1
                return
            if i < len(factors):
                omitted -= density_loss[i]
                amplification *= norm[i]
        count = high // divisor - (low - 1) // divisor
        if count <= 5000 or PRIMES[j] >= 1009:
            # Keeping extra multiples is safe. The exact verifier checks the entire progression.
            if emit is not None:
                emit(("residual", divisor))
            leaves.append((low, high, divisor))
            return
        q = PRIMES[j]
        if emit is not None:
            emit(("split", PRIMES[j+1]))
        search((*fixed, q), divisor * q, j + 1)
        search(fixed, divisor, j + 1)

    search((2,), 2, 1)
    return leaves, pruned


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    verify_large_range()
    with args.output.open('w') as out:
        for bits in range(4, 80):
            leaves, pruned = cover_band(bits)
            for row in leaves:
                print(*row, file=out)
            print(bits, len(leaves), pruned, flush=True)
