"""Exact counts for Conjecture 2 of Callan, Jelínek and Mansour (2023).

Run with Python 3: python3 research/inversion-sequences/check.py
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb


CASES = {
    110: (("101", "102", "110"), ("021", "100", "101")),
    129: (("100", "110", "201"), ("100", "120", "210")),
}


def pattern(a, b, c):
    values = sorted({a, b, c})
    return "".join(str(values.index(v)) for v in (a, b, c))


def counts(patterns, limit):
    # Once a pair (a,b) has appeared, each forbidden completion stays
    # forbidden for the rest of the word, even across nonadjacent positions.
    completions = [
        [sum(1 << c for c in range(limit) if pattern(a, b, c) in patterns)
         for b in range(limit)]
        for a in range(limit)
    ]
    states = {(0, 0): 1}
    totals = [1]
    for position in range(limit):
        next_states = defaultdict(int)
        for (seen, forbidden), ways in states.items():
            for b in range(position + 1):
                bit = 1 << b
                if forbidden & bit:
                    continue
                updated = forbidden
                for a in range(position):
                    if seen & (1 << a):
                        updated |= completions[a][b]
                next_states[seen | bit, updated] += ways
        totals.append(sum(next_states.values()))
        states = next_states
    return totals


def direct_counts(length):
    patterns = [group for pair in CASES.values() for group in pair]
    totals = dict.fromkeys(patterns, 0)
    for word in product(*(range(i + 1) for i in range(length))):
        observed = {pattern(*triple) for triple in combinations(word, 3)}
        for group in patterns:
            if observed.isdisjoint(group):
                totals[group] += 1
    return totals


def extension_histogram(group, length):
    """Number of valid prefixes having each possible number of children."""
    def valid(word):
        return all(pattern(*t) not in group for t in combinations(word, 3))

    histogram = Counter()
    for word in product(*(range(i + 1) for i in range(length))):
        if valid(word):
            children = sum(valid((*word, x)) for x in range(length + 1))
            histogram[children] += 1
    return dict(sorted(histogram.items()))


@cache
def gap_continuations(gaps, growing, steps):
    if steps == 0:
        return 1
    total = 0
    for i, width in enumerate(gaps):
        stays_growing = growing and i == len(gaps) - 1
        total += gap_continuations((width + stays_growing,), stays_growing, steps - 1)
        for offset in range(1, width):
            child = (*gaps[:i], offset, width - offset + stays_growing)
            total += gap_continuations(child, stays_growing, steps - 1)
    return total


@cache
def right_continuations(choices, late_zero_available, steps):
    if steps == 0:
        return 1
    positive = sum(right_continuations(k, late_zero_available, steps - 1)
                   for k in range(2, choices + 2))
    if late_zero_available:
        return positive + right_continuations(choices, False, steps - 1)
    return positive


def main():
    totals = {group: counts(group, 14) for pair in CASES.values() for group in pair}
    for length in range(8):
        for group, direct in direct_counts(length).items():
            assert totals[group][length] == direct, (group, length)
    print("length     class 110     class 129")
    for length in range(15):
        row = [length]
        for left, right in CASES.values():
            assert totals[left][length] == totals[right][length], (left, right, length)
            row.append(totals[left][length])
        if length:
            assert row[1] == comb(2 * length - 2, length - 1)
            assert row[1] == gap_continuations((2,), True, length - 1)
            after_first_positive = sum(
                right_continuations(k, True, length - zeros - 1)
                for zeros in range(1, length) for k in range(2, zeros + 2)
            )
            assert row[1] == 1 + after_first_positive
        print(f"{row[0]:6} {row[1]:13} {row[2]:13}")
    for case, length in [(110, 3), (129, 4)]:
        left, right = CASES[case]
        print(f"Class {case}, length {length}, children per prefix:")
        print(left, extension_histogram(left, length))
        print(right, extension_histogram(right, length))


if __name__ == "__main__":
    main()
