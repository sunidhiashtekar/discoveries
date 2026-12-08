"""Count self-distributive triples and cross-check Van Name's tables (Python 3)."""
from functools import cache
from itertools import product


def deposit(mask, value):
    result = 0
    while mask and value:
        lowest = mask & -mask
        if value & 1:
            result |= lowest
        value >>= 1
        mask ^= lowest
    return result


@cache
def free_components(n, left, right):
    parent = list(range(n + 1))  # n denotes the fixed bit zero

    def root(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    i = j = 0
    components = n
    for bit in range(n):
        a, b = (left >> bit) & 1, (right >> bit) & 1
        x, y = root(i if a else n), root(j if b else n)
        if x != y:
            parent[x] = y
            components -= 1
        i += a
        j += b
    return components


def count(n):
    size = 1 << n
    answer = 0
    for u, v in product(range(size), repeat=2):
        a = (u - 1) % size
        left = deposit(a, (v - 1) % size)
        right = deposit((deposit(a, v) - 1) % size, a)
        answer += 1 << free_components(n, left, right)
    return answer


def recursive_table(previous):
    half = len(previous)
    size = 2 * half
    rows = []
    for x in range(1, size + 1):
        if x == size:
            row = list(range(1, size + 1))
        elif x > half:
            row = [v + half for v in previous[x - half - 1]] * 2
        else:
            row = [x + 1]
            for y in range(2, half + 1):
                old = previous[x - 1][y - 1]
                row.append(old + (half if half <= row[-1] < size else 0))
            row *= 2
        rows.append(row)
    return rows


if __name__ == '__main__':
    published = [1, 8, 64, 512, 4080, 32304, 253840, 1978992, 15310352,
                 117588080, 897021712]
    rows = [[1]]
    for n, expected in enumerate(published):
        size = 1 << n
        if n and n <= 7:
            rows = recursive_table(rows)
        if n <= 7:
            for x, y in product(range(1, size + 1), repeat=2):
                assert rows[x-1][y-1] == size - deposit((size-x-1) % size, size-y)
        if n <= 5:
            op = lambda x, y: rows[x-1][y-1]
            brute = sum(op(x, op(y, z)) == op(op(x, y), op(x, z))
                        for x, y, z in product(range(1, size + 1), repeat=3))
            assert brute == expected
        actual = count(n)
        assert actual == expected, (n, actual, expected)
        print(n, actual)
