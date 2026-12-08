"""Recompute the classification, reconstruct its witnesses and check each rectangle."""
import json
from functools import cache
from itertools import combinations
from pathlib import Path
from levels import graphs,network_candidates
from layouts import all_layouts,slicing
from slicing import Q,layer,squares,transpose


def verify_layout(side, labels, rows):
    assert sorted(r[0] for r in rows)==list(labels)
    assert sum(k*(k+1) for k in labels)==side*side
    for k,x,y,w,h in rows:
        assert sorted((w,h))==[k,k+1] and 0<=x<=side-w and 0<=y<=side-h
    for (_,x,y,w,h),(_,a,b,c,d) in combinations(rows,2):
        assert x+w<=a or a+c<=x or y+h<=b or b+d<=y


def sliced_witness(side,labels):
    @cache
    def search(w,h,stock):
        if len(stock)==1:
            k=stock[0]
            return ((k,0,0,w,h),) if sorted((w,h))==[k,k+1] else ()
        for mask in range(1,(1<<len(stock))-1,2):
            left=tuple(k for i,k in enumerate(stock) if mask>>i&1)
            right=tuple(k for i,k in enumerate(stock) if not mask>>i&1)
            area=sum(k*(k+1) for k in left)
            for axis in (0,1):
                cross=(h,w)[axis]
                if area%cross:continue
                cut=area//cross
                if not 0<cut<(w,h)[axis]:continue
                u,v,dx,dy=(cut,h,cut,0) if axis==0 else (w,cut,0,cut)
                a=search(u,v,left)
                if a:
                    b=search(w-dx,h-dy,right)
                    if b:return a+tuple((k,x+dx,y+dy,r,s) for k,x,y,r,s in b)
        return ()
    out=search(side,side,tuple(labels))
    verify_layout(side,labels,out); assert slicing(out)
    return out


def main():
    root=Path(__file__).resolve().parent
    saved=json.loads((root/'witnesses.json').read_text())
    eight=json.loads((root/'eight-pieces.json').read_text())
    for n in range(1,9):
        actual=set()
        for m in range(1,n+1):
            for edges in graphs(n,m):
                actual.update(network_candidates(edges,m))
        records=[r for r in saved+eight if len(r['labels'])==n]
        assert actual=={(r['side'],tuple(r['labels'])) for r in records}
        for r in records:
            verify_layout(r['side'],r['labels'],r['example'])
            arrangements=all_layouts(r['side'],r['labels'])
            assert len(arrangements)==r['layouts_modulo_symmetry']
            assert not any(slicing(a) for a in arrangements)
        print(n,'pieces:',len(records),'inventories and',
              sum(r['layouts_modulo_symmetry'] for r in records),'layouts',flush=True)
    small=[r for r in saved+eight if len(r['labels'])<=8]
    pairs=[(u,v) for u,v in combinations(small,2) if set(u['labels']).isdisjoint(v['labels'])]
    assert len(pairs)==8 and min(len(u['labels'])+len(v['labels']) for u,v in pairs)==15
    assert not any(all(set(u['labels']).isdisjoint(v['labels']) for u,v in combinations(t,2))
                   for t in combinations(small,3))
    unit=(Q(1),Q(1),((Q(1),Q(0)),)); states={1:{unit,transpose(unit)}}
    inventory=set()
    for n in range(1,12):
        if n>1:states[n]=layer(states,n)
        for state in states[n]:
            for h in squares(state):
                assert isinstance(h,int),'unexpected infinite family'
                stock=tuple(sorted(int(a*h+b) for a,b in state[2]))
                inventory.add((h,stock))
        if n<=8:assert not inventory
        if n==9:assert inventory=={(r['side'],tuple(r['labels'])) for r in saved if len(r['labels'])==9}
        print(n,'slicing profiles:',len(states[n]),flush=True)
    valid=sorted((len(a)+len(b),s,t,a,b) for (s,a),(t,b) in combinations(sorted(inventory),2)
                 if set(a).isdisjoint(b))
    total,s,t,a,b=valid[0];assert total==21
    for side,stock in [(s,a),(t,b)]+[(r['side'],tuple(r['labels'])) for r in saved if len(r['labels'])==9]:
        sliced_witness(side,stock)
    print('Two slicing squares:',total,'pieces, sides',s,t)


if __name__=='__main__':
    main()
