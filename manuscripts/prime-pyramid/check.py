"""Exact endpoint and deletion tests for small prime-sum graphs."""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path


def is_prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def adjacency(n):
    return {
        1 << i: sum(1 << j for j in range(n) if i != j and is_prime(i + j + 2))
        for i in range(n)
    }


def first_failure(m):
    """Return the first deletion size that fails and a witness."""
    graph = adjacency(2 * m)
    full = (1 << (2 * m)) - 1
    odds = sum(1 << i for i in range(0, 2 * m, 2))
    evens = full ^ odds

    @cache
    def endpoints(mask, start):
        if mask == start:
            return start
        # Grow a path from its first vertex; collect all possible last vertices.
        smaller = mask ^ start
        result = 0
        for neighbor in bits(smaller & graph[start]):
            result |= endpoints(smaller, neighbor)
        return result

    tested = 0
    for d in range(m):
        for od in combinations(bits(odds), d):
            for ev in combinations(bits(evens), d):
                remaining = full ^ (sum(od) | sum(ev))
                for start in bits(remaining & odds):
                    possible = endpoints(remaining, start)
                    for end in bits(remaining & evens):
                        tested += 1
                        if not end & possible:
                            endpoints.cache_clear()
                            return (m, min(v.bit_count() for v in graph.values()), d, tested,
                                    tuple(x.bit_length() for x in od + ev),
                                    start.bit_length(), end.bit_length())
    raise AssertionError('No obstruction in this graph')


def earliest(n):
    graph = adjacency(n)
    last = 1 << (n - 1)

    @cache
    def finish(current, unused):
        if not unused:
            return () if current == last else None
        for nxt in bits(unused & graph[current]):
            if nxt == last and unused != last:
                continue
            tail = finish(nxt, unused ^ nxt)
            if tail is not None:
                return (nxt.bit_length(),) + tail
        return None

    row = (1,) + finish(1, (1 << n) - 2)
    assert sorted(row) == list(range(1, n + 1)) and row[-1] == n
    assert all(is_prime(a + b) for a, b in zip(row, row[1:]))
    return row


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--oeis-table', type=Path, help='OEIS b051237.txt')
    args = parser.parse_args()
    for m, expected in enumerate([0, 1, 1, 1, 2, 2, 2], start=3):
        outcome = first_failure(m)
        assert outcome[2] == expected
        print('deletion test', *outcome, flush=True)
    prefix = [1]
    while len(prefix) < 24:
        x = 1
        while x in prefix or not is_prime(x + prefix[-1]):
            x += 1
        prefix.append(x)
    flattened = []
    for n in range(1, 25):
        row = earliest(n)
        flattened.extend(row)
        agree = next((i for i in range(n) if row[i] != prefix[i]), n)
        print('row', n, 'common prefix', agree, 'permutation', *row)

    if args.oeis_table:
        official = {}
        for line in args.oeis_table.read_text().splitlines():
            if line.strip() and not line.lstrip().startswith('#'):
                index, entry = map(int, line.split())
                official[index] = entry
        assert all(official[i] == x for i, x in enumerate(flattened, start=1))
        print('Matched', len(flattened), 'entries in the OEIS table.')
