"""A finite word certificate and an explicit orbit for three class transpositions."""
from math import gcd

SWAPS = ((0, 3, 35, 48), (1, 2, 16, 32), (3, 20, 5, 25))


def directions(swap):
    a, m, b, n = swap
    assert (a - b) % gcd(m, n)
    return ((a, m, b, n), (b, n, a, m))


def extend(path, branch):
    """Return affine signatures at all visited sites on the new common domain."""
    a, m, b, n = branch
    y, step = path[-1]
    g = gcd(m, step)
    if (a - y) % g:
        return None
    period = m // g
    t = ((a-y)//g * pow(step//g, -1, period)) % period
    # Admissible old parameters have the form t + period * new_parameter.
    old = tuple((v + stride*t, stride*period) for v, stride in path)
    v, stride = old[-1]
    end = (b + n*((v-a)//m), n*(stride//m))
    return None if end in old else (*old, end)


def simple_word_counts():
    paths = [((0, 1),)]
    branches = [b for swap in SWAPS for b in directions(swap)]
    counts = [len(paths)]
    for _ in range(20):
        new_paths = []
        for path in paths:
            for b in branches:
                extended = extend(path, b)
                if extended is not None:
                    new_paths.append(extended)
        paths = new_paths
        counts.append(len(paths))
    assert counts[-2] > 0 and counts[-1] == 0
    return counts


def apply_swap(x, swap):
    for a, m, b, n in directions(swap):
        t, rem = divmod(x-a, m)
        if rem == 0:
            return b+n*t
    return x


def orbit(seed, swaps):
    seen, todo = {seed}, [seed]
    while todo:
        x = todo.pop()
        for swap in swaps:
            y = apply_swap(x, swap)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


if __name__ == "__main__":
    print("Word counts through depth 20:", simple_word_counts())
    mixed = orbit(9692980208, SWAPS)
    assert len(mixed) == 94
    print("Orbit size of 9692980208:", len(mixed))
    for t in range(1, 9):
        swaps = [(0, 2**i, 2**(i-1), 2**i) for i in range(1, t+1)]
        assert orbit(0, swaps) == set(range(2**t))
    print("Aligned sharpness examples checked through eight generators.")
