"""Small permutation models testing the conclusions. Python 3.10+, SymPy 1.14."""
from fractions import Fraction
from math import prod
from sympy.combinatorics import Permutation, PermutationGroup


def field(p, f):
    # F_4 = F_2[t]/(t^2+t+1), F_9 = F_3[t]/(t^2+1),
    # F_16 = F_2[t]/(t^4+t+1), F_27 = F_3[t]/(t^3-t-1).
    q = p**f
    relation = {(2, 2): 3, (3, 2): 2, (2, 4): 3, (3, 3): 4}.get((p, f), 0)
    def add(x, y):
        return sum(((x//p**i + y//p**i) % p)*p**i for i in range(f))
    def mul(x, y):
        s = 0
        for i in range(f):
            for _ in range(y//p**i % p):
                s = add(s, x)
            upper, x = x//(q//p), x*p % q
            for _ in range(upper):
                x = add(x, relation)
        return s
    # A cyclic multiplicative group on all nonzero elements certifies the field.
    for a in range(1, q):
        x, orbit = 1, set()
        for _ in range(q-1):
            orbit.add(x)
            x = mul(x, a)
        if x == 1 and orbit == set(range(1, q)):
            return add, mul, a
    raise ValueError('Non-field')


def test(p, k, f, index):
    # A block of size Q for each point of F_q.
    Q, q = p**k, p**f
    plus, times, primitive = field(p, k)
    add, mul, generator = field(p, f)
    assert index in (1, 2) and (Q-1) % index == 0 and q > 2 and Q > 2
    def block(i, a, b):
        return Permutation([j*Q+(plus(mul_x, b) if j == i else x)
                            for j in range(q) for x in range(Q)
                            for mul_x in [times(a, x) if j == i else 0]])
    def lift(a, b):
        return Permutation([add(mul(a, j), b)*Q+x for j in range(q) for x in range(Q)])
    translations = [block(i, 1, p**r) for i in range(q) for r in range(k)]
    shifts = [lift(1, p**r) for r in range(f)]
    scalar = [block(i, primitive, 0) for i in range(q)]
    # base scalar tuples whose product belongs to the index-h subgroup
    torus = [scalar[0]**index]+[g*(scalar[0]**-1) for g in scalar[1:]]
    G = PermutationGroup(translations + torus + shifts + [lift(generator, 0)])
    V = PermutationGroup(translations)
    U = PermutationGroup(shifts)
    P = PermutationGroup(translations+shifts)
    order = int(G.order())
    assert order == Q**q * (Q-1)**q // index * q * (q-1)
    assert P.is_subgroup(G) and not P.is_normal(G)
    assert int(P.order()) == Q**q*q and V.order() == Q**q and U.order() == q
    assert all(A.is_abelian and all(x.order()==p for x in A.generators) for A in (V,U))
    # Faithful action on additive dual vectors via a trace pairing.
    # The scalar group acts freely on the all-ones dual vector. Every top
    # permutation fixes it. Its stabilizer acts doubly transitively on q points.
    orbit = int(PermutationGroup(torus).order())
    assert orbit == (Q-1)**q//index
    top = [tuple(add(mul(a,x),b) for x in range(q)) for a in range(1,q) for b in range(q)]
    assert len(set(top)) == len(top) == q*(q-1)
    assert {g[:2] for g in top} == {(i,j) for i in range(q) for j in range(q) if i!=j}
    char = [sum(i==x for i,x in enumerate(g))-1 for g in top]
    assert sum(x*x for x in char) == len(top)
    degree = orbit * (q-1)
    assert degree * int(P.order()) == order and degree % p
    ratio = Fraction(degree**2,order)
    assert ratio > Fraction(1,p)
    if q == 9:
        # Avoid enumerating all commutators of the derived generators on
        # 243 points. Compute the two scalar layers modulo 2 and 13.
        import nine
        derived_orders = nine.ds
        assert (p,k,f,index) == (3,3,2,1)
        assert derived_orders[0] == order and derived_orders[3] == V.order()
    else:
        derived = G.derived_series()
        assert len(derived) == 5 and derived[-1].order() == 1
        assert V.is_subgroup(derived[3]) and V.order() == derived[3].order()
        derived_orders = [int(x.order()) for x in derived]
    # Generate actual lower central subgroups without using the formula.
    sizes = [int(g.order()) for g in P.lower_central_series()]
    if q == 9:
        assert sizes == nine.orders and degree == nine.degree
    assert sizes[-1] == 1 and len(sizes)-1 == 1+f*(p-1)
    # Predict every later lower central rank from monomial degrees as well.
    poly = [1]
    for _ in range(f):
        poly = [sum(poly[max(0,i-p+1):i+1]) for i in range(len(poly)+p-1)]
    assert sizes[1:] == [Q**sum(poly[i:]) for i in range(1,len(poly)+1)]
    # Every element has pth power in V. A product of one shift and one
    # single-block translation attains the upper bound p^2.
    assert V.is_normal(P) and (translations[0]*shifts[0]).order() == p*p
    print(f'p={p} Q={Q} q={q} index={index} d={degree} R={ratio}', flush=True)
    print(f'  derived={derived_orders}', flush=True)
    print(f'  Sylow lower central={sizes} class={len(sizes)-1} exponent={p*p}', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not disable checks')
    for args in [(5,1,1,1), (7,1,1,2), (2,4,2,1), (3,3,1,1), (3,3,2,1)]:
        test(*args)
