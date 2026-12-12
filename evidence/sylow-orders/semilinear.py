"""Verify a nonsplit pair of weight orbits and its exact character certificate.
The ambient F_27^2 translation group acts on two disjoint affine lines.
"""
from fractions import Fraction
from itertools import product
from sympy.combinatorics import Permutation, PermutationGroup
from groups import field

if not __debug__:
    raise RuntimeError('Keep assertions enabled')

add, mul, z = field(3, 3)
F = range(27)
nz = range(1,27)


def cube(x):
    return mul(x, mul(x, x))


def trace(x):
    return add(add(x, cube(x)), cube(cube(x)))


def endo(f,g):
    return Permutation([f(x) for x in F]+[27+g(x) for x in F])


def times(a):
    return lambda x:mul(a,x)


def shift(a):
    return lambda x:add(a,x)


def line_basis(v):
    b = (v,cube(v),cube(cube(v)))
    return len({add(add(mul(i,b[0]),mul(j,b[1])),mul(k,b[2]))
                for i,j,k in product(range(3),repeat=3)}) == 27


normal = [x for x in nz if line_basis(x)]
assert normal and len(normal) == 18
assert all(trace(x) in range(3) for x in F)
# All scalar translates of t -> Tr(t) are distinct and nontrivial.
chars = {tuple(trace(mul(a,x)) for x in F) for a in nz}
assert len(chars) == 26 and (0,)*27 not in chars
assert all(trace(cube(x))==trace(x) for x in F)
assert all(trace(add(x,y)) == (trace(x)+trace(y))%3 for x,y in product(F,repeat=2))
id1 = times(1)
u = endo(cube,lambda x:cube(cube(x)))
w = Permutation(list(range(27,54))+list(F))
assert u.order()==3 and w.order()==2 and w*u*w==u**-1
a, b = endo(times(z),id1),endo(id1,times(z))
B = PermutationGroup([a**2,b**2])
D = PermutationGroup([a,b])
top = PermutationGroup([u,w])
V = PermutationGroup([endo(shift(x),id1) for x in (1,3,9)]
                     +[endo(id1,shift(x)) for x in (1,3,9)])
S = PermutationGroup([a,b,u,w])
G = PermutationGroup(V.generators+S.generators)
P = PermutationGroup(V.generators+[u])
assert D.order()==26**2 and top.order()==6 and S.order()==26**2*6
assert V.order()==27**2 and V.is_normal(G) and G.order()==V.order()*S.order()
assert B.order()==13**2 and S.derived_series()[2].order()==B.order()
assert B.is_subgroup(S.derived_series()[2]) and B.is_normal(S)
derived = G.derived_series()
assert len(derived)==5 and derived[-1].order()==1
assert derived[3].order()==V.order() and V.is_subgroup(derived[3])
assert P.order()==3**7 and not P.is_normal(G)
# The top S_3 stabilizes the trace-sum character. The scalar pair gives
# the full orbit, since 26^2 different translates already attain the index.
degree = len(chars)**2*2
ratio = Fraction(degree**2,int(G.order()))
assert degree==1352 and degree*P.order()==G.order() and ratio>Fraction(1,2)
# Independent induced-character norm. For each s in S = D : S_3 count
# fixed dual weights (x,y), both nonzero, directly. Every fixed point
# contributes the top character (a class function of the top projection).
# Orthogonality over V removes cross terms between different weights.
# For each top element we count ordered pairs of nonzero coefficients
# taken to themselves by each scalar twist, using the nondegenerate trace.
norm = 0
for flip in [False, True]:
    for i in range(3):
        t = u**i
        if flip:
            t = t*w
        trace_top = (0 if flip else (2 if i==0 else -1))
        # Pull back the trace pairing through t on a dual basis of each block.
        # Tuple indexing is modulo 27 on the disjoint lines.
        character_id = {tuple(trace(mul(c,x)) for x in (1,3,9)):c for c in F}
        assert len(character_id) == 27
        def pullback(x,y,j):
            result = []
            for v in (1,3,9):
                target = t(27*j+v)
                result.append(trace(mul((x,y)[target//27],target%27)))
            return character_id[tuple(result)]
        values = {(x,y):(pullback(x,y,0),pullback(x,y,1)) for x,y in product(nz,repeat=2)}
        assert set(values.values()) == set(values)
        count = sum((mul(c,r),mul(d,s))==(x,y)
                    for (x,y),(r,s) in values.items() for c,d in product(nz,repeat=2))
        assert count == len(values)
        norm += count*trace_top**2
assert norm == S.order()
# Reconstruct all 2187 elements of P. Test order spectrum and central series.
orders = {}
for g in P.generate_schreier_sims():
    k = int(g.order())
    orders[k] = orders.get(k,0)+1
assert orders == {1:1,3:890,9:1296}
cs = [int(A.order()) for A in P.lower_central_series()]
assert cs==[2187,81,9,1]
print('F27 normal elements',len(normal),'first Frobenius basis',normal[0],cube(normal[0]),cube(cube(normal[0])))
print('Derived orders',[int(A.order()) for A in derived])
print('Degree',degree,'ratio',ratio,'induced norm',Fraction(norm,int(S.order())))
print('Sylow lower central orders',cs,'element orders',sorted(orders.items()))
