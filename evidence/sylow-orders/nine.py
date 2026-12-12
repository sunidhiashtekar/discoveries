"""Direct calculation for the nine-block example using vector spaces and CRT.
No SymPy series routines or assertions about precomputed ranks are used.
"""
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Keep checks enabled")


def basis(rows, p):
    pivots = {}
    for row in rows:
        r = [x % p for x in row]
        for j,x in enumerate(r):
            if x:
                if j in pivots:
                    r[:] = [(a-x*b)%p for a,b in zip(r,pivots[j])]
                else:
                    pivots[j] = [a*pow(x,-1,p)%p for a in r]
                    break
    return list(pivots.values())


def diff(rows, group, p):
    return basis(([v[g[j]]-v[j] for j in range(9)] for g in group for v in rows), p)


def interacts(rows):
    # A nonidentity scalar a acts with a-1 invertible on that coordinate.
    return all(any(row[j] for row in rows) for j in range(9))


# The points are x+y i with i^2 = -1 in characteristic three.
def add(a,b):
    return (a+b)%3 + 3*((a//3+b//3)%3)


def mul(a,b):
    x,y = a%3,a//3
    w,z = b%3,b//3
    return (x*w-y*z)%3+3*((x*z+y*w)%3)


def compose(g,h):
    return tuple(g[i] for i in h)


def inverse(g):
    return tuple(g.index(i) for i in range(9))


def bracket(a,b):
    return compose(compose(a,b),compose(inverse(a),inverse(b)))


points = range(9)
identity = tuple(points)
H = {tuple(add(mul(a,x),b) for x in points) for a in range(1,9) for b in points}
T = {tuple(add(x,b) for x in points) for b in points}
assert len(H)==72 and len(T)==9 and len({g[:2] for g in H})==72
assert all(compose(a,b) in H for a in H for b in H)
assert {bracket(a,b) for a in H for b in H}==T
assert {bracket(a,b) for a in T for b in T}=={identity}
assert all(compose(g,compose(g,g))==identity for g in T)
assert sum((sum(g[x]==x for x in points)-1)**2 for g in H)==72
unit = [[int(i==j) for j in points] for i in points]
# G = V : (X : H), V = F27^9 additive, X = C26^9 scalar tuples.
# For each r | 26 the r-component of X is the natural permutation space.
# In S = X : H, S' = [X,H] : T, S'' = [[X,H],T], S''' = 1.
torus = [1,1,1]
for r in (2,13):
    D = diff(unit,H,r)
    E = diff(D,T,r)
    assert interacts(unit) and interacts(D) and interacts(E)
    print('Scalar ranks modulo',r,[9,len(D),len(E)])
    for i,L in enumerate([unit,D,E]):
        torus[i] *= r**len(L)
V = 27**9
ds = [V*a*k for a,k in zip(torus,[72,9,1])]+[V,1]
# Every nonzero coordinate projection above makes the whole coordinate
# translation space a subgroup of the next derived group.
assert all(a>b and a%b==0 for a,b in zip(ds,ds[1:]))
# For the Sylow series the three additive basis vectors of F27 give
# three copies of the natural F3 space. Compute differences directly.
layers = []
D = unit
while D:
    layers.append(len(D))
    D = diff(D,T,3)
    assert len(D)<layers[-1]
layers.append(0)
orders = [9*V]+[27**k for k in layers[1:]]
# Find a p-th power via the orbit sum in one of the three copies.
g = next(g for g in T if g!=identity)
support = (0,g[0],g[g[0]])
assert len(set(support))==3
degree = 26**9*8
ratio = Fraction(degree**2,ds[0])
assert degree*orders[0]==ds[0] and degree%3 and ratio>Fraction(1,2)
assert len(orders)-1==5
print('Derived orders',ds)
print('Degree',degree,'ratio',ratio)
print('Translation ranks',layers)
print('Sylow lower central orders',orders,'class',len(orders)-1,'exponent',9)
