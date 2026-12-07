"""Replay the Air-crypto/PEIWEIWU-AYS obstruction with exact divisor ratios."""
from collections import Counter
from heapq import heappop, heappush
from math import gcd, isqrt

LIMIT = 3983546286720


def divisors(n):
    values = [1]
    p = 2
    while p * p <= n:
        base = values[:]
        power = 1
        while n % p == 0:
            n //= p
            power *= p
            values.extend(power * d for d in base)
        p = 3 if p == 2 else p + 2
    if n > 1:
        values += [d * n for d in values]
    return sorted(values)


def prime(q):
    return q > 1 and all(q % d for d in range(2, isqrt(q) + 1))


def row(m):
    ds = divisors(m)
    lower = sum(m % (d + 1) == 0 for d in ds)
    delta = Counter()
    for d in ds:
        for t in (d - 1, d):
            oblong = t * (t + 1)
            if not oblong:
                continue
            q = oblong // gcd(m, oblong)
            if 1 < q <= LIMIT // m:
                delta[q] += 1
    return lower, delta


def replay():
    queue = [1]
    seen = {1}
    records = []
    peak = -1
    while queue:
        m = heappop(queue)
        score, delta = row(m)
        if score <= peak:
            continue
        records.append((m, score, delta))
        peak = score
        for q in delta:
            if prime(q) and m * q not in seen:
                seen.add(m * q)
                heappush(queue, m * q)
    witness = row(LIMIT)[0]
    assert (len(records), peak, witness) == (61, 122, 123)
    return records


if __name__ == '__main__':
    records = replay()
    print('Parents, all divisor entries, all nontrivial residuals, maximum row length:')
    print(len(records), sum(len(divisors(m)) for m, _, _ in records),
          sum(len(delta) for _, _, delta in records),max(len(divisors(m)) for m,_,_ in records))
    for m, score, delta in records:
        print(m, score, len(divisors(m)), len(delta))
