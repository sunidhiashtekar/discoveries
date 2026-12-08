"""Classify square sides of slicing dissections by distinct integer oblongs."""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import argparse

# A state records W=cH+d and the sorted affine short sides of all pieces.
def transpose(state):
    c, d, tiles = state
    return 1/c, -d/c, tuple(sorted((a/c, b-a*d/c) for a,b in tiles))


def layer(states, n):
    found = set()
    for i in range(1, n//2+1):
        left = sorted(states[i]); right = sorted(states[n-i])
        for j, (c, d, a) in enumerate(left):
            for e, f, b in (right[j:] if 2*i == n else right):
                if not set(a).isdisjoint(b):
                    continue
                joined = c+e, d+f, tuple(sorted(a+b))
                found.add(joined)
                found.add(transpose(joined))
    return found


def viable(tiles, height):
    sizes = [a*height+b for a,b in tiles]
    return (height>0 and all(s.denominator==1 and s>0 for s in sizes)
            and len(sizes)==len(set(sizes)))


def squares(state):
    c,d,tiles = state
    if c!=1:
        h=d/(1-c)
        return [int(h)] if h.denominator==1 and viable(tiles,h) else []
    if d!=0:
        return []
    # Integrality repeats modulo the common denominator. Above all positivity
    # thresholds and all pairwise crossings, acceptable residues last forever.
    threshold=max([Q(0)]+[-b/a for a,b in tiles]+
                  [(e-b)/(a-f) for (a,b),(f,e) in combinations(tiles,2) if a!=f])
    start=max(1,int(threshold)+1)
    period=lcm(*(q.denominator for pair in tiles for q in pair))
    forever=[h%period for h in range(start,start+period) if viable(tiles,h)]
    if forever:
        return [('progression',period,tuple(sorted(forever)),start)]
    return []


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('limit',type=int)
    args=ap.parse_args()
    h=(Q(1),Q(1),((Q(1),Q(0)),))
    states={1:{h,transpose(h)}}
    for n in range(1,args.limit+1):
        if n>1: states[n]=layer(states,n)
        sides=set()
        for state in states[n]:
            sides.update(squares(state))
        print(n,'profiles',len(states[n]),'square sides',sorted(sides,key=str),flush=True)


if __name__=='__main__':
    main()
