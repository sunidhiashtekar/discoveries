"""Replay the search's deferred seeds using arbitrary-precision integers."""

from math import isqrt
from pathlib import Path
import sys


def expand(k):
    return (isqrt(5 * (5 * k + 2) ** 2) + 5 * k) // 10


def successor(k):
    pivot = (isqrt(5 * k * k) - k) // 2
    for candidate in (pivot, pivot + 1):
        if expand(candidate) == k:
            return candidate
    return 2 * k


def verify(path):
    lines = Path(path).read_text().splitlines()
    if not lines or not lines[-1].startswith("COMPLETE "):
        raise ValueError("The input must end with a complete scan.")
    starts = []
    for line in lines[:-1]:
        tag, start, _ = line.split()
        if tag != "DEFER":
            raise ValueError(f"Unexpected record {tag}")
        starts.append(int(start))

    settled = {1, 14}
    peak = (0, 0)
    for start in starts:
        current = start
        orbit = set()
        while current not in settled:
            if current in orbit:
                raise ValueError(f"New cycle from {start} at {current}")
            orbit.add(current)
            current = successor(current)
        peak = max(peak, (max(orbit, default=0), start))
        settled.update(orbit)
    print(f"Verified {len(starts)} deferred starts")
    print(f"Maximum replayed state {peak[0]} from {peak[1]}")
    print(f"All scaled starts through {lines[-1].split()[1]} settle")


if __name__ == "__main__":
    verify(sys.argv[1])
