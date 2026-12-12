"""Enumerate AGL(2,3) directly and compute the degree-16 character.
The two-dimensional affine maps act on 0..8 by column vectors.
Only Python's standard library is used. Run with python3 -B affine3.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

def check(a,b):
    if a != b: raise ArithmeticError((a,b))

F=range(3)
V=list(product(F,repeat=2))
I=tuple(range(9))
def mul(g,h):
    return tuple(g[x] for x in h)

def inv(g):
    return tuple(g.index(x) for x in I)

def closed(generators):
    S={I}
    step=[]
    for g in generators:
        if g in S: continue
        step.append(g)
        work=list(S)
        while work:
            h=work.pop()
            for a in step:
                t=mul(h,a)
                if t not in S:
                    S.add(t)
                    work.append(t)
    return S

def derived(G):
    # Every commutator of *elements*, without assumptions on a generating set.
    return closed(mul(inv(mul(y,x)),mul(x,y)) for x in sorted(G) for y in sorted(G))

def series(G):
    sizes=[len(G)]
    while len(G)>1:
        D=derived(G)
        if len(D)>=len(G): raise ArithmeticError('derived series stalled')
        G=D
        sizes.append(len(G))
    return sizes

def permutation(a,b,c,d,r,s):
    return tuple(3*((a*x+b*y+r)%3)+(c*x+d*y+s)%3 for x,y in V)

def trace(a,b,c,d,r,s):
    # The dual orbit comprises the eight nonzero rows. A fixed row gives
    # the standard S3 character of the row stabilizer times its translation
    # phase. Coefficients count 1, omega, omega^2 separately.
    acc=[0,0,0]
    for x,y in V[1:]:
        if ((x*a+y*c)%3,(x*b+y*d)%3)!=(x,y): continue
        # On the affine line of row complements modulo the fixed row, the
        # trace of the permutation module minus constants is fixed points - 1.
        fixed=sum(((u*a+v*c)%3,(u*b+v*d)%3)==(u,v) for u,v in V if (x*v-y*u)%3==1) if (a*d-b*c)%3==1 else 1
        # If determinant is -1, the affine map t -> -t + k on the three
        # normalized complements (rescale by the determinant) fixes one.
        acc[(x*r+y*s)%3]+=fixed-1
    check(acc[1],acc[2])
    return acc[0]-acc[1]

def test():
    char={}
    P=set()
    for a,b,c,d in product(F,repeat=4):
        if not (a*d-b*c)%3: continue
        for r,s in V:
            g=permutation(a,b,c,d,r,s)
            char[g]=trace(a,b,c,d,r,s)
            if (a,c,d)==(1,0,1): P.add(g)
    G=set(char)
    check(len(G),432)
    check(closed(sorted(G)),G)
    check(closed(sorted(P)),P)
    check(char[I],16)
    check(sum(v*v for v in char.values()),len(G))
    # Centrality and the exact group-algebra projection identity.
    inverses={x:inv(x) for x in G}
    for g in G:
        check(char[inverses[g]],char[g])
        check(sum(char[x]*char[mul(inverses[x],g)] for x in G),27*char[g])
        if any(char[mul(x,g)]!=char[mul(g,x)] for x in G):
            raise ArithmeticError('not central')
    Gsizes=series(G)
    Psizes=series(P)
    check(Gsizes,[432,216,72,18,9,1])
    check(Psizes,[27,3,1])
    check(all(mul(mul(x,x),x)==I for x in P),True)
    check(sum(all(mul(x,y)==mul(y,x) for y in P) for x in P),3)
    print('AGL(2,3) derived orders',Gsizes)
    print('Sylow 3 derived orders',Psizes,'center 3 exponent 3')
    print('Character counts',sorted(Counter(char.values()).items()))
    print('Character norm 1, convolution and centrality passed')
    print('degree',char[I],'ratio',Fraction(char[I]**2,len(G)))
if __name__=='__main__':test()
