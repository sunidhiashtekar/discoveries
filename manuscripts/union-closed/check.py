"""Exhaust small union-closed families and check the threshold bounds."""
from itertools import combinations
from math import comb


def bounds(c, k):
    if k == 0 or c == 1:
        return c, c
    d = (c - 1).bit_length() - 1
    extra = c - 1 - 2**d
    lower = 1 + extra + sum(comb(k+d, i) for i in range(d+1))
    n = k+c-2
    upper = 1 + max(c-1, sum(comb(n, i) for i in range(d+1)))
    return lower, upper


def separating_set(family):
    blocks = [family] if family else []
    coordinates = 0
    while any(len(block) > 1 for block in blocks):
        block = next(b for b in blocks if len(b) > 1)
        difference = block[0] ^ block[1]
        bit = difference & -difference
        coordinates |= bit
        blocks = [group for b in blocks for group in (
            [s for s in b if s & bit], [s for s in b if not s & bit]) if group]
    return coordinates


def check_construction(c, k):
    d = (c-1).bit_length()-1
    ground = k+d
    top = (1 << ground)-1
    family = [s for s in range(1 << ground) if s.bit_count() >= k]
    for j in range(c-1-2**d):
        top |= 1 << (ground+j)
        family.append(top)
    assert len(family)+1 == bounds(c, k)[0]
    assert all(a | b in family for a,b in combinations(family, 2))
    for bits in combinations(range(top.bit_length()), k):
        shared = sum(1 << bit for bit in bits)
        assert sum(s & shared == shared for s in family) <= c-1


def kernel_size(c, k):
    return max(r*k+c-1-2**(r-1) for r in range(1, (c-1).bit_length()+1))


def check_sharp_kernels():
    count = 0
    for c in range(2, 10):
        for k in range(1, 4):
            for r in range(1, (c-1).bit_length()+1):
                blocks = [((1 << k)-1) << (k*i) for i in range(r)]
                family = [sum(blocks[i] for i in range(r) if mask & (1<<i))
                          for mask in range(1, 1<<r)]
                top = (1<<(r*k))-1
                for j in range(c-1-2**(r-1)):
                    top |= 1 << (r*k+j)
                    family.append(top)
                for chosen in combinations(range(top.bit_length()), k):
                    mask = sum(1<<i for i in chosen)
                    assert sum((s & mask) == mask for s in family) < c
                for bit in range(top.bit_length()):
                    images = [s & ~(1<<bit) for s in family]
                    assert min(s.bit_count() for s in images) < k or len(set(images)) < len(images)
                assert top.bit_count() == r*k+c-1-2**(r-1)
                count += 1
    print(f"Verified {count} irreducible examples attaining the candidate terms of the kernel bound.")


def main():
    count = 0
    for encoded in range(1 << 16):
        family = [s for s in range(16) if encoded & (1 << s)]
        if any(not encoded & (1 << (a | b)) for a,b in combinations(family, 2)):
            continue
        count += 1
        for k in range(1, 5):
            large = [s for s in family if s.bit_count() >= k]
            if not large:
                continue
            frequency = max(sum((s & t) == t for s in large)
                            for t in range(16) if t.bit_count() == k)
            c = frequency+1
            assert len(large) < bounds(c,k)[1]
            universe = max(large, key=int.bit_count)
            columns = {}
            for bit in (1, 2, 4, 8):
                if bit & universe:
                    columns.setdefault(tuple(bool(s & bit) for s in large), bit)
            representatives = sum(columns.values())
            assert representatives.bit_count() <= k+c-2
            smallest = min(u.bit_count() for u in range(16)
                           if len({s & u for s in large}) == len(large)
                           and all((s & u).bit_count() >= k for s in large))
            assert smallest <= kernel_size(c,k)
            if len(large) < c:
                continue
            top = max(large, key=int.bit_count)
            anchors = [s for s in large if s != top][:c-1]
            core = top
            coordinates = 0
            for anchor in anchors:
                core &= anchor
                cone = [s for s in large if (s & anchor) == anchor]
                witness = separating_set(cone)
                assert witness.bit_count() <= c-2
                coordinates |= witness
            coordinates |= core
            assert core.bit_count() < k
            assert coordinates.bit_count() <= k-1+(c-1)*(c-2)
            assert len({s & coordinates for s in large}) == len(large)
    check_sharp_kernels()
    for c in range(2, 13):
        for k in range(5):
            check_construction(c, k)
    print(f"Verified all {count} union-closed families on four labeled points, including the empty family.")
    print("Verified 55 lower-bound constructions for 2 <= c <= 12 and 0 <= k <= 4.")


if __name__ == "__main__":
    main()
