"""Independently check every exceptional modulus and every order certificate, using FLINT."""
import argparse
from hashlib import sha256
from pathlib import Path
from flint import fmpz


def replay(intervals, table, residue=3):
    remaining = set()
    for line in intervals.read_text().splitlines():
        low, high, divisor = map(int, line.split())
        assert divisor % 2 == 0
        first = (-low) % divisor + low
        for n in range(first, high + 1, divisor):
            if n % 4 == residue - 1:
                remaining.add(n + 1)
    count = len(remaining)
    witnesses = 0
    for line in table.open():
        p, a, b = map(int, line.split())
        remaining.remove(p)
        assert fmpz(p).is_prime() and 0 < a < b < a + b < p
        factors = [int(q) for q, _ in fmpz(p - 1).factor()]
        for x in (a, b, a+b, a*b*(a+b)):
            assert pow(x, p-1, p) == 1
            assert all(pow(x, (p-1)//q, p) != 1 for q in factors)
        witnesses += 1
    assert not any(fmpz(p).is_prime() for p in remaining)
    print(f'{count} moduli; {witnesses} prime witnesses; {len(remaining)} composites.')
    print('progressions SHA-256', sha256(intervals.read_bytes()).hexdigest())
    print('witnesses SHA-256', sha256(table.read_bytes()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('intervals', type=Path)
    parser.add_argument('table', type=Path)
    parser.add_argument('--residue', type=int, choices=(1, 3), default=3)
    args = parser.parse_args()
    replay(args.intervals, args.table, args.residue)
