"""Check the five-point parity obstruction for two distinct crossing sites."""
from itertools import combinations

def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *tail = vertices
    yield from matchings(tail)
    for other in tail:
        for rest in matchings([x for x in tail if x != other]):
            yield ((first, other),) + rest

def counts_at(site, subset):
    edges = sum(a in subset and b in subset for a, b in site)
    return edges * (edges - 1) // 2

for n in range(4, 7):
    vertices = tuple(range(n))
    choices = [m for m in matchings(vertices) if len(m) >= 2]
    tested = passed_four = survived = 0
    for first, second in combinations(choices, 2):
        if len(set(first).intersection(second)) >= 2:
            continue
        tested += 1
        def count(q):
            return counts_at(first, q) + counts_at(second, q)
        if any(count(q) > 1 for q in combinations(vertices, 4)):
            continue
        passed_four += 1
        if all(count(q) % 2 == 1 for q in combinations(vertices, 5)):
            survived += 1
    print(f'{n} vertices: {tested} distinct pairs, {passed_four} pass four-point uniqueness, {survived} pass five-point parity.')
    assert survived == 0
