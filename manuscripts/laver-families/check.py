"""Check sparse lifts of classical Laver tables by direct finite enumeration."""
from functools import cache
from fractions import Fraction
from itertools import product


def read(word, column):
    return word[(column - 1) % len(word)]


@cache
def classical(size):
    rows = {size: tuple(range(1, size + 1))}
    for x in range(size - 1, 0, -1):
        word = [x + 1]
        while word[-1] != size:
            new = read(rows[word[-1]], x + 1)
            assert new > word[-1]
            word.append(new)
        rows[x] = tuple(word)
    return rows


def reduced(x, size):
    return (x - 1) % size + 1


def lift(rows, size, base, labels, cap):
    result = classical(2 * size).copy()
    for x in range(1, 2 * size + 1):
        if reduced(x, base) not in labels:
            continue
        w = rows[reduced(x, size)]
        upper = tuple(a + size for a in w)
        if x > size:
            result[x] = upper
        elif cap and size == base and x == 1:
            result[x] = (*w[:-1], 2 * size)
        else:
            result[x] = w + upper
    return result


def check_lift(old, new, base, labels):
    size, top = len(old),len(new)
    good = {x for x in new if reduced(x, base) > max(labels)}
    for x,w in new.items():
        assert w[0] == (x % top) + 1 and w[-1] == top
        assert len(w) & (len(w)-1) == 0 and tuple(sorted(set(w))) == w
        for y in new:
            value = read(w, y)
            assert reduced(value, size) == read(old[reduced(x, size)], reduced(y, size))
            if x == top:
                assert value == y
            if x in good and y in good:
                assert value in good and value == read(classical(top)[x], y)
    return Fraction(len(good), top)


def defects(rows):
    def op(x, y):
        return read(rows[x], y)
    return sum(op(x, op(y,z)) != op(op(x,y), op(x,z))
               for x,y,z in product(rows, repeat=3))


def main():
    base, labels = 8, {1, 3}
    variants = [lift(classical(base), base, base, labels, cap) for cap in (False, True)]
    p = len(classical(base)[1])
    witness = (1,p - 1,1)
    for cap, rows in enumerate(variants):
        old = classical(base)
        for level in range(1, 4):
            top = len(rows)
            good = check_lift(old, rows, base, labels)
            assert all(len(rows[v]) >= 2**level for v in labels)
            failures = defects(rows)
            assert Fraction(top**3 - failures, top**3) >= good**3
            x,y,z = witness
            f = lambda i,j: read(rows[i],j)
            print('cap',bool(cap),'size',top,'periods',[len(rows[v]) for v in sorted(labels)],
                  'defects',failures,'of',top**3,'witness values',f(x,f(y,z)),f(f(x,y),f(x,z)))
            old,rows = rows,lift(rows,top,base,labels,bool(cap))
    x,y,z = witness
    assert any(read(r[x],read(r[y],z)) != read(r[read(r[x],y)], read(r[x],z)) for r in variants)


if __name__ == '__main__':
    main()
