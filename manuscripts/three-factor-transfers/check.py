"""Direct checks of the cubic obstruction and its residue counts."""
from math import isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def quadratics(n):
    return ((n-2)*(n-1)+1, (n+1)*(n+2)+1,
            n*n+3 if n % 2 == 0 else (n*n+3)//4)


def counts(p):
    # Enumerate the affine curve independently by the ratio a/c.
    cubes = [0] * p
    for c in range(1, p):
        cubes[c**3 % p] += 1
    points = sum(cubes[-pow(s*(s+1), -1, p) % p] for s in range(1, p-1))
    squares = {i*i % p for i in range(1, p)}
    characters = [0 if (x := (n**6-108) % p) == 0 else
                  (1 if x in squares else -1) for n in range(p)]
    # A nonzero root w yields n^2 = w^2 + 4/w. Test n against that image.
    image = {(w*w+4*pow(w, -1, p)) % p for w in range(1, p)}
    missing = [n for n in range(p) if n*n % p not in image]
    assert 3*len(missing) == 2*p + sum(characters) - points
    if p % 3 == 2:
        assert 3*len(missing) == p+1
    assert (3*len(missing)-p-2)**2 <= 49*p
    return missing


def main():
    assert sum((3, 34, 40)) == 77 and prod((3, 34, 40)) == 15*16*17
    assert all(prime(q) for q in quadratics(77))
    for p in range(5, 2001, 2):
        if prime(p):
            missed = counts(p)
            assert missed
            if p < 59:
                print(p, missed[0], len(missed))
    assert all((w**3-w+4) % 3 for w in range(3))
    print('Checked every prime from 5 through 2000, the exceptional prime 3, and the example 77.')


if __name__ == '__main__':
    main()
