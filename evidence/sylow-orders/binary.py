"""Characteristic two minimum example. Python 3.10+, SymPy 1.14.0."""
from fractions import Fraction
from itertools import product
from sympy.combinatorics import Permutation, PermutationGroup
from groups import field
if not __debug__:
    raise RuntimeError('Do not disable checks')

F = range(16)
add, mul, z = field(2,4)
def sq(x):
    return mul(x,x)
def bar(x):
    return sq(sq(x))
def tr(x):
    return add(add(x,bar(x)),add(sq(x),sq(bar(x))))
def affine(i,a,b):
    return Permutation([16*j+(add(mul(a,x),b) if i==j else x)
                        for j in range(3) for x in F])
def auto(bits):
    return Permutation([16*i+(bar(x) if bit else x)
                        for i,bit in enumerate(bits) for x in F])
cycle = Permutation([(i+16)%48 for i in range(48)])
moves = [auto((1,1,0)),auto((1,0,1))]
torus = [affine(i,z,0) for i in range(3)]
vecs = [affine(i,1,2**b) for i in range(3) for b in range(4)]
G = PermutationGroup(vecs+torus+moves+[cycle])
P = PermutationGroup(vecs+moves)
V = PermutationGroup(vecs)
H = PermutationGroup(moves+[cycle])
S = PermutationGroup(torus+moves+[cycle])
assert all(tr(x) in (0,1) and tr(bar(x))==tr(x) for x in F)
assert all(add(x,y)==x^y for x,y in product(F,repeat=2))
assert all(tr(x^y)==tr(x)^tr(y) for x,y in product(F,repeat=2))
dual = {tuple(tr(mul(a,x)) for x in F) for a in F if a}
assert len(dual)==15 and (0,)*16 not in dual
# Enumerate the actual contragredient orbit in dual coordinates.
# Use pullbacks (taking inverses does not change the orbit).
coeff = {tuple(tr(mul(a,1<<j)) for j in range(4)):a for a in F}
assert len(coeff)==16
def pull(g,x):
    def at(i,j):
        v = g(i*16+(1<<j))
        return tr(mul(x[v//16],v%16))
    return tuple(coeff[tuple(at(i,j) for j in range(4))] for i in range(3))
seed = (1,1,1)
assert all(pull(g,seed)==seed for g in H.generators)
todo, seen = [seed],{seed}
while todo:
    v = todo.pop()
    for g in S.generators:
        u = pull(g,v)
        if u not in seen:
            todo.append(u)
            seen.add(u)
assert seen == set(product(range(1,16),repeat=3))
assert S.order()==15**3*12 and H.order()==12==S.order()//len(seen)
assert V.order()==4096 and V.is_normal(G) and G.order()==S.order()*V.order()
assert P.order()==2**14 and not P.is_normal(G)
# The degree-three character is the deleted permutation character of A4.
# Realize the same top group on the four even-parity binary triples.
points = [x for x in product(range(2),repeat=3) if sum(x)%2==0]
top = {tuple(points.index(tuple(v[j]^x[(j+k)%3] for j in range(3)))
             for x in points) for k in range(3) for v in points}
assert len(top)==12 and len({(g[0],g[1]) for g in top})==12
assert sum((sum(i==v for i,v in enumerate(g))-1)**2 for g in top)==12
degree = len(seen)*3
ratio = Fraction(degree**2,int(G.order()))
assert degree==10125 and G.order()==degree*P.order() and ratio>Fraction(1,2)
ds = G.derived_series()
assert len(ds)==5 and ds[4].order()==1
assert ds[3].order()==V.order() and V.is_subgroup(ds[3])
B = S.derived_series()[2]
assert B.order()==5**3 and B.is_abelian and B.is_normal(S)
assert all(b.order()==5 for b in B.generators if not b.is_identity)
# Find a permutation basis independently, with no field tables assumed.
pairs = []
for i in F:
    for j in F:
        vec = (i,bar(i),j,bar(j))
        span = {0}
        for v in vec:
            span |= {x^v for x in span}
        if len(span)==16:
            pairs.append(vec)
assert pairs
cs = [int(x.order()) for x in P.lower_central_series()]
assert cs==[2**14,2**6,1]
counts = {}
for g in P.generate_schreier_sims():
    o = int(g.order())
    counts[o] = counts.get(o,0)+1
assert counts=={1:1,2:4863,4:11520}
print('F16 paired bases',len(pairs),'first basis',pairs[0])
print('Derived orders',[int(A.order()) for A in ds])
print('Dual orbit',len(seen),'degree',degree,'ratio',ratio,'B order',B.order())
print('Sylow lower central orders',cs,'element orders',sorted(counts.items()))
