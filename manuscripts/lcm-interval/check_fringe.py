"""Exact fixed-LCM sums, deficit semigroups, and mixed-radix divisors."""
from collections import defaultdict
from functools import cache
from heapq import heappop, heappush
from math import factorial, gcd, isqrt, lcm, prod


@cache
def divisors(n):
    small = [i for i in range(1, isqrt(n) + 1) if n % i == 0]
    return tuple(small + [n // i for i in reversed(small) if i * i != n])


def exact_sums(k, m):
    states = {1: 1}  # bit t records total t
    for _ in range(k):
        nxt = defaultdict(int)
        for current, mask in states.items():
            for d in divisors(m):
                nxt[lcm(current, d)] |= mask << d
        states = nxt
    return states[m]


def apery(m):
    steps = [m - d for d in divisors(m) if d < m]
    dist = [float("inf")] * m
    dist[0] = 0
    queue = [(0, 0)]
    while queue:
        weight, r = heappop(queue)
        if weight != dist[r]:
            continue
        for step in steps:
            total = weight + step
            t = total % m
            if total < dist[t]:
                dist[t] = total
                heappush(queue, (total, t))
    return dist


def check_top(k):
    m = factorial(k)
    mask = exact_sums(k, m)
    low = (mask & -mask).bit_length() - 1
    dist = apery(m)
    for d in range((k*m+1)//2):
        assert bool((mask >> (k*m-d)) & 1) == (d >= dist[d % m])
    hole = next(i for i in range(low, k*m+1) if not ((mask >> i) & 1))
    full = all(bool((mask >> n) & 1) == (k*m-n >= dist[(k*m-n) % m])
               for n in range(low, k*m+1))
    assert full and hole == k*m - (max(dist)-m)
    print(f"k={k}: minimum={low}, first missing={hole}, "
          f"largest semigroup gap={max(dist)-m}, full interval agrees={full}")


def divisor_table(m):
    # Distinct divisors, each used at most once. Keep minimum lengths and witnesses.
    paths = [None] * (m+1)
    paths[0] = ()
    for d in divisors(m):
        for v in range(m, d-1, -1):
            prior = paths[v-d]
            if prior is not None and (paths[v] is None or len(prior)+1 < len(paths[v])):
                paths[v] = prior+(d,)
    assert all(p is not None for p in paths)
    return paths


def blocks(k, start):
    m = factorial(k)
    left = m
    factors = []
    for z in range(start, start+k):
        take = gcd(left, z)
        left //= take
        factors.append(z//take)
    assert left == 1
    grouped = []
    block = 1
    for a in factors:
        if a > m:
            raise ValueError("factor too large for this grouping")
        if a*block > m:
            grouped.append(block)
            block = 1
        block *= a
    if block > 1:
        grouped.append(block)
    assert prod(grouped)*m == prod(range(start, start+k))
    return grouped


def mixed(r, radices, table):
    scale = 1
    terms = []
    for a in radices:
        r, digit = divmod(r, a)
        terms.extend(scale*d for d in table[digit])
        scale *= a
    terms.extend(scale*d for d in table[r])
    return terms


def main():
    for k in range(3, 9):
        check_top(k)
    witness = (128, 81, 5, 7, 420, 2592, 60480, 90720)
    assert sum(witness) == 154433 and lcm(*witness) == factorial(9)
    total = corrected = 0
    for k in range(3, 7):
        m = factorial(k)
        table = divisor_table(m)
        for start in range(1, min(6, m-k+1)+1):
            factors = blocks(k, start)
            whole = prod(range(start, start+k))
            for r in range(whole+1):
                terms = mixed(r, factors, table)
                assert sum(terms) == r and all(whole % d == 0 for d in terms)
                total += 1
                if len(terms)+1 <= k-1:
                    padded = terms+[len(terms)+1]+[1]*(k-2-len(terms))+[whole]
                    assert len(padded) == k and lcm(*padded) == whole
                    assert sum(padded) == k+whole-1+r
                    corrected += 1
    print(f"Verified {total} mixed-radix sums and {corrected} exact-arity LCM witnesses.")


if __name__ == "__main__":
    main()
