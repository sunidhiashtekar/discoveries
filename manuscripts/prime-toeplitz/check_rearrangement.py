"""Check the centered set inequality directly for all masks through order 8."""
from itertools import combinations


def verify(n):
    centered = sorted(range(n), key=lambda j: (abs(2*j-n+1), -j))
    # For even n, the right of the central pair comes first. The first k
    # form contiguous intervals whose centers differ by at most one half.
    reference = {}
    for r in range(n + 1):
        for s in range(n + 1):
            histogram = [0] * n
            for i in centered[:r]:
                for j in centered[:s]:
                    histogram[abs(i-j)] += 1
            reference[r,s] = [sum(histogram[:k+1]) for k in range(n)]
    sets = [xs for r in range(n+1) for xs in combinations(range(n), r)]
    for X in sets:
        for Y in sets:
            counts = [0] * n
            for i in X:
                for j in Y:
                    counts[abs(i-j)] += 1
            # The best symmetric set with k positive distances selects the
            # k largest off-diagonal counts. Multiplicities include both signs.
            peak = counts[0]
            bounds = reference[len(X),len(Y)]
            assert peak <= bounds[0]
            for k, c in enumerate(sorted(counts[1:], reverse=True), 1):
                peak += c
                assert peak <= bounds[k], (n, X, Y, k)
    print(n, len(sets)**2, flush=True)


if __name__ == '__main__':
    for n in range(1,9):
        verify(n)
