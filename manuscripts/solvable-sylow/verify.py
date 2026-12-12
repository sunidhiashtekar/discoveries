"""Small, independent permutation models and exact character checks.
Run with Python 3.10+ and SymPy 1.14.0. No saved output is read.
"""
from fractions import Fraction
from math import prod
from sympy.combinatorics import Permutation, PermutationGroup

# The representation of a field element is its base-p coefficient vector,
# constant term first. The table specifies X^f in each quotient.
MOD = {(2, 2): 3, (2, 4): 3, (3, 1): 2, (3, 3): 4}


def field(p, f):
    q = p**f

    def add(x, y):
        return sum(((x // p**j + y // p**j) % p) * p**j for j in range(f))

    def step(x):
        high = x // (q // p)
        x = x*p % q
        for _ in range(high):
            x = add(x, MOD[p, f])
        return x

    def mul(x, y):
        r = 0
        while y:
            for _ in range(y % p):
                r = add(r, x)
            x, y = step(x), y//p
        return r

    # A quotient by a monic polynomial is a field if every nonzero
    # element is invertible. Find a generator for the scalars too.
    for a in range(1, q):
        assert any(mul(a, x) == 1 for x in range(q))
    for u in range(1, q):
        x, powers = 1, set()
        for _ in range(q-1):
            powers.add(x)
            x = mul(x, u)
        if x == 1 and len(powers) == q-1:
            break
    else:
        raise ValueError("No primitive element")
    return add, mul, u


def affine(p, f):
    q = p**f
    add, mul, u = field(p, f)
    move = tuple(add(x, 1) for x in range(q))
    scale = tuple(mul(x, u) for x in range(q))
    group = [tuple(add(mul(a, x), b) for x in range(q))
             for a in range(1, q) for b in range(q)]
    assert len(set(group)) == q*(q-1)
    # The character is the number of fixed points minus one.
    char = [sum(i == y for i, y in enumerate(g))-1 for g in group]
    assert sum(t*t for t in char) == len(group)
    return move, scale, group, char


def on_cosets(p, f, j, elements):
    # Enumerate the orbit of a subspace as subsets under the affine action.
    # The stabilizer also contains any scalars preserving the subspace.
    q = p**f
    reps = sorted({tuple(sorted(g[:p**(f-j)])) for g in elements})
    idx = {g:i for i,g in enumerate(reps)}
    return {g:tuple(idx[tuple(sorted(g[y] for y in h))] for h in reps) for g in elements}


def check(p, k, f, j):
    # f = 0 selects the sharpness construction with top group C_p.
    Q = p**k
    move, scale, base, values = affine(p, k)
    if f:
        u, v, top, theta = affine(p, f)
        action = on_cosets(p, f, j, top)
        generators = [action[u],action[v]]
        top_degree = p**f-1
    else:
        top = [tuple((i+a)%p for i in range(p)) for a in range(p)]
        action = {x:x for x in top}
        generators = [top[1]]
        theta, top_degree = [1]*p, 1
    n = len(generators[0])
    assert len(set(action.values())) == len(top)

    def block(b, m):
        return Permutation([i*Q+(m[x] if b == i else x)
                            for i in range(n) for x in range(Q)])

    def lift(a):
        return Permutation([a[i]*Q+x for i in range(n) for x in range(Q)])

    V = [block(i, move) for i in range(n)]
    basegens = V + [block(i, scale) for i in range(n)]
    G = PermutationGroup(basegens+[lift(g) for g in generators])
    add, _, _ = field(p,k)
    translations = [block(i, tuple(add(x,p**r) for x in range(Q)))
                    for i in range(n) for r in range(k)]
    P = PermutationGroup(translations+[lift(generators[0])] +
                         ([lift(action[g]) for g in top if all(g[x]!=x for x in range(p**f))]
                          if f else []))
    order = int(G.order())
    degree = (Q-1)**n * top_degree
    assert order == len(top)*len(base)**n
    part = order
    while part%p == 0:
        part //= p
    assert part == degree and P.is_subgroup(G) and P.order() == order//part
    assert not P.is_normal(G)
    ds = [int(h.order()) for h in G.derived_series()]
    cs = [int(h.order()) for h in P.lower_central_series()]
    assert ds[-1] == cs[-1] == 1
    assert len(ds)-1 == (4 if f else 3)
    assert len(cs)-1 == (p-1)*j+1

    # For a cycle of length s the product of the s base elements is
    # uniform. Sum the squared trace over all base choices by cycles.
    norm_num = 0
    for g,t in zip(top,theta):
        cycles = Permutation(action[g]).full_cyclic_form
        assert sum(map(len,cycles)) == n
        norm_num += t*t*prod(len(base)**(len(c)-1)*sum(x*x for x in values)
                             for c in cycles)
    assert norm_num == order
    ratio = Fraction(degree**2,order)
    assert ratio > Fraction(1,2) if f else ratio < Fraction(1,p)
    print(f'p={p} Q={Q} q={p**f if f else "cyclic"} j={j} degree={degree}'
          f' ratio={ratio} norm=1 normal=False',flush=True)
    print('  derived orders',ds,'Sylow lower central orders',cs,flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for args in [(2,2,0,1),(2,4,2,2),(2,4,2,1),(3,3,0,1),(3,3,1,1)]:
        check(*args)
