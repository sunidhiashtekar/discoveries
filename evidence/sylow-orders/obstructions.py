"""Independent finite checks for Sections 6 and 7. Standard library only."""
from itertools import product,permutations,combinations
from collections import Counter

def check(b):
    if not b: raise ArithmeticError('failed check')

def closure(I,gens,mul):
    S={I}
    work=[I]
    while work:
        x=work.pop()
        for a in gens:
            y=mul(x,a)
            if y not in S:
                S.add(y)
                work.append(y)
    return frozenset(S)

def generating_set(I,G,mul):
    gens=[]
    S={I}
    for g in sorted(G):
        if g not in S:
            gens.append(g)
            S=closure(I,gens,mul)
            if len(S)==len(G):break
    check(S==G)
    return tuple(gens)

def six():
    # Six odd quadratic forms with the same polar form. Their differences
    # distinguish every vector in the four-dimensional space.
    def dot(x,y):return (x&y).bit_count()%2
    def f(x):return (x&(x>>1)&5).bit_count()%2
    odd=[i for i in range(16) if sum(f(x)==dot(i,x) for x in range(16))==6]
    check(len(odd)==6)
    check(all(any(dot(a^b,x) for a,b in combinations(odd,2)) for x in range(1,16)))
    print("Six quadratic forms, coefficient masks",odd,"differences span")
    # Fix one 5-cycle c. If an overgroup were solvable, every <c,g>
    # would be solvable. Test all 720 choices of g, deduplicating subgroups.
    letters=list(permutations(range(6)))
    idx={p:i for i,p in enumerate(letters)}
    table=[[idx[tuple(a[x] for x in b)] for b in letters] for a in letters]
    def mul(x,y):return table[x][y]
    inv=[row.index(0) for row in table]
    c=idx[(1,2,3,4,0,5)]
    C=closure(0,[c],mul)
    normal={g for g in range(720) if mul(mul(g,c),inv[g]) in C}
    check(len(normal)==20)
    def soluble(G):
        while len(G)>1:
            # Normal closure of generator commutators under the generators.
            A=generating_set(0,G,mul)
            L={mul(inv[mul(y,x)],mul(x,y)) for x,y in combinations(A,2)}
            work=list(L)
            while work:
                x=work.pop()
                for a in A:
                    y=mul(mul(a,x),inv[a])
                    if y not in L:
                        L.add(y)
                        work.append(y)
            D=closure(0,sorted(L),mul)
            if D==G:return False
            G=D
        return True
    groups={}
    for g in range(720):
        H=closure(0,[c,g],mul)
        if H not in groups:groups[H]=soluble(H)
        check(groups[H]==(g in normal))
    print("S6 generators tested",len(letters),"solvable precisely in normalizer",len(normal))
    print("Distinct extensions by (order, solvability)",sorted(Counter((len(h),s) for h,s in groups.items()).items()))

def normalizers():
    # F4 = F2[t]/(t^2+t+1), elements 0,1,t,1+t encoded as 0..3.
    R=range(4)
    F=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    V=list(product(R,repeat=3))
    def row(i):return (i>>4,(i>>2)&3,i&3)
    check([row(i) for i in range(64)]==V)
    def enc(a,b,c):return 16*a+4*b+c
    dot=[[F[a][u]^F[b][v]^F[c][w] for u,v,w in V] for a,b,c in V]
    def cols(Y):
        (a,b,c),(d,e,f),(g,h,i)=map(row,Y)
        return enc(a,d,g),enc(b,e,h),enc(c,f,i)
    def mul(X,Y):
        u,v,w=cols(Y)
        a,b,c=(dot[i] for i in X)
        return enc(a[u],a[v],a[w]),enc(b[u],b[v],b[w]),enc(c[u],c[v],c[w])
    I=(16,4,1)
    def inv(Y):
        (a,b,c),(d,e,f),(g,h,i)=map(row,Y)
        A,B,C=F[e][i]^F[f][h],F[d][i]^F[f][g],F[d][h]^F[e][g]
        det=F[a][A]^F[b][B]^F[c][C]
        if not det:return None
        s=F[F[det][det]]
        D,E,G=F[b][i]^F[c][h],F[a][i]^F[c][g],F[a][h]^F[b][g]
        H,J,K=F[b][f]^F[c][e],F[a][f]^F[c][d],F[a][e]^F[b][d]
        return enc(s[A],s[D],s[H]),enc(s[B],s[E],s[J]),enc(s[C],s[G],s[K])
    P=closure(I,[(32,4,1),(4,1,16)],mul)
    check(len(P)==81)
    # Find all subgroups of the Sylow 3-group of size 27 by adjoining
    # generators. Every subgroup of GL3(4) of these orders is conjugate
    # to one of those considered here.
    found={frozenset({I})}
    work=list(found)
    while work:
        H=work.pop()
        gen=generating_set(I,H,mul)
        for x in P-H:
            L=closure(I,gen+(x,),mul)
            if L not in found:
                found.add(L)
                if len(L)<27:work.append(L)
    targets=sorted([H for H in found if len(H)>=27 and
                    any(mul(x,y)!=mul(y,x) for x,y in combinations(H,2))],
                    key=lambda H:(len(H),sorted(H)))
    check([len(H) for H in targets]==[27,27,27,81])
    generators=[generating_set(I,H,mul) for H in targets]
    N=[[] for H in targets]
    total=0
    for y in product(range(1,64),repeat=3):
        z=inv(y)
        if z is None:continue
        total+=1
        check(mul(y,z)==I)
        for j,H in enumerate(targets):
            if all(mul(mul(y,x),z) in H for x in generators[j]):
                N[j].append(y)
    check(total==181440)
    print("GL3(4) matrices",total,"subgroups by size within one Sylow 3-group",sorted(Counter(map(len,found)).items()))
    for H,T in zip(targets,N):
        invol=[x for x in T if x!=I and mul(x,x)==I]
        check(not any(mul(x,y)==mul(y,x) for x,y in combinations(invol,2)))
        exponent=3 if all(mul(mul(x,x),x)==I for x in H) else 9
        print("order",len(H),"exponent",exponent,"normalizer",len(T),"involutions",len(invol),"no four-group")

if __name__=='__main__':
    six()
    normalizers()
