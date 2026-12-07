"""Check the first 2,000 starts of the pawn walk, up to 5,000 moves each."""
from math import isqrt


def label(x, y):
    return (x + y) * (x + y + 1) // 2 + y + 1


def coords(value):
    diagonal = (isqrt(8 * (value - 1) + 1) - 1) // 2
    y = value - 1 - diagonal * (diagonal + 1) // 2
    return diagonal - y, y


def trace(start, limit):
    path = [start]
    visited = {start}
    x, y = coords(start)
    for _ in range(limit):
        value = path[-1]
        step = 1 + value % 2
        choices = []
        for dx, dy in ((step, 0), (0, -step), (-step, 0), (0, step)):
            a, b = x + dx, y + dy
            if min(a, b) < 0:
                continue
            target = label(a, b)
            if target % 2 != value % 2 and target not in visited:
                choices.append((target, a, b))
        if not choices:
            return path, True
        target, x, y = min(choices)
        visited.add(target)
        path.append(target)
    return path, False


def ray(index):
    k, r = divmod(index, 4)
    return label(k + 1, 5 * k + (0, 2, 3, 5)[r])


def main():
    predicted = []
    while ray(len(predicted)) <= 2000:
        predicted.append(ray(len(predicted)))
    escape_indices = {value: i for i, value in enumerate(predicted)}
    finite = longest = 0
    for start in range(1, 2001):
        path, stopped = trace(start, 5000)
        assert stopped == (start not in escape_indices)
        if stopped:
            finite += 1
            longest = max(longest, len(path))
        else:
            i = escape_indices[start]
            assert path[:i + 1] == predicted[:i + 1][::-1]
            for t, value in enumerate(path[i:]):
                k, r = divmod(t, 4)
                assert value == label(4 * k + (1, 0, 2, 3)[r], 0)
    print(f'{finite} terminated, longest {longest} visited squares. '
          f'{len(predicted)} matched the escape formula through move 5000.')


if __name__ == '__main__':
    main()
