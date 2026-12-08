"""Exact horizontal-level necessary conditions for squares tiled by distinct oblongs."""
from fractions import Fraction
from math import lcm
import argparse
from itertools import combinations_with_replacement
def graphs(n,m):
 incoming=[0]*(m+1)
 edges=[]
 def add(i,budget):
  if i==m:
   if not budget and incoming[m]: yield tuple(edges)
   return
  if i and not incoming[i]: return
  for count in range(1,budget-(m-i-1)+1):
   for dest in combinations_with_replacement(range(i+1,m+1),count):
    if any(dest[j]==dest[j+2] for j in range(len(dest)-2)):continue
    if i+1 not in dest and not incoming[i+1]: continue
    if sum(not incoming[v] and v not in dest for v in range(i+1,m+1))>budget-count:continue
    for v in dest: incoming[v]+=1;edges.append((i,v))
    yield from add(i+1,budget-count)
    for v in dest:incoming[v]-=1;edges.pop()
 yield from add(0,n)


def inverse(matrix):
    n=len(matrix)
    rows=[[Fraction(v) for v in row]+[Fraction(j==i) for j in range(n)]
          for i,row in enumerate(matrix)]
    for i in range(n):
        # A grounded connected graph Laplacian is positive definite.
        pivot=rows[i][i]
        assert pivot
        rows[i]=[v/pivot for v in rows[i]]
        for j in range(n):
            if i!=j and rows[j][i]:
                q=rows[j][i]
                rows[j]=[a-q*b for a,b in zip(rows[j],rows[i])]
    return [r[n:] for r in rows]


def free_parameters(scale, slopes, offsets, short_affines):
    # All internal levels must increase strictly, and all short sides are
    # positive. Apply each inequality a*H+b>0 as an integer bound on H.
    lo,hi=1,None
    positive=[(b-a,y-x) for a,b,x,y in zip(slopes,slopes[1:],offsets,offsets[1:])]
    for a,b in positive+short_affines:
        if a>0:lo=max(lo,(-b)//a+1)
        elif a<0:
            upper=(b-1)//(-a)
            hi=upper if hi is None else min(hi,upper)
        elif b<=0:return
    if hi is not None and hi<lo:return
    if len(set(short_affines))<len(short_affines):return
    last_crossing=max([0]+[(d-b)//(a-c) for i,(a,b) in enumerate(short_affines)
                           for c,d in short_affines[:i] if a!=c])
    end=hi if hi is not None else max(lo,last_crossing+1)+scale-1
    for h in range(lo,end+1):
        if all((a*h+b)%scale==0 for a,b in zip(slopes,offsets)):
            yield h
            if hi is None and h>last_crossing:
                # Every h + j*scale with j>=0 then works as well.
                yield ('unbounded',h,scale)
                return


def network_candidates(edges, m):
    degree=[[0]*(m+1) for _ in range(m+1)]
    for u,v in edges:
        degree[u][u]+=1; degree[v][v]+=1
        degree[u][v]-=1; degree[v][u]-=1
    inv=inverse([row[1:m] for row in degree[1:m]])
    scale=lcm(1,*(x.denominator for row in inv for x in row))
    mat=[[int(scale*x) for x in row] for row in inv]
    slopes=[0]+[sum(-x*row[m] for x,row in zip(r,degree[1:m])) for r in mat]+[scale]
    bottom=[(i,v) for i,(u,v) in enumerate(edges) if u==0]
    denom=scale-sum(slopes[v] for i,v in bottom)
    for mask in range(1<<len(edges)):
        signs=[1 if mask>>i&1 else -1 for i in range(len(edges))]
        if any(edges[i]==edges[i-1] and signs[i]<=signs[i-1] for i in range(1,len(edges))):
            continue
        rhs=[0]*(m+1)
        for (u,v),sign in zip(edges,signs):
            rhs[u]+=sign;rhs[v]-=sign
        offsets=[0]+[sum(x*y for x,y in zip(r,rhs[1:m])) for r in mat]+[0]
        numer=sum(offsets[v]+scale*signs[i] for i,v in bottom)
        if denom:
            if numer%denom or numer//denom<=0:continue
            candidates=[numer//denom]
        elif numer:continue
        else:
            shorts=[(slopes[v]-slopes[u],offsets[v]-offsets[u]+scale*min(0,s))
                    for (u,v),s in zip(edges,signs)]
            candidates=free_parameters(scale,slopes,offsets,shorts)
        for h in candidates:
            if isinstance(h,tuple):
                raise RuntimeError(('infinite candidate family',edges,signs,h))
            levels=[a*h+b for a,b in zip(slopes,offsets)]
            if any(v%scale for v in levels) or any(a>=b for a,b in zip(levels,levels[1:])):
                continue
            labels=sorted((levels[v]-levels[u])//scale+min(0,s) for (u,v),s in zip(edges,signs))
            if labels[0]>0 and len(set(labels))==len(labels):
                assert sum(k*(k+1) for k in labels)==h*h
                yield h,tuple(labels)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('limit',type=int)
    args=ap.parse_args()
    for n in range(1,args.limit+1):
        found=set(); count=0
        for m in range(1,n+1):
            for edges in graphs(n,m):
                count+=1
                found.update(network_candidates(edges,m))
        print(n,'graphs',count,'candidates',sorted(found),flush=True)


if __name__=='__main__':
    main()
