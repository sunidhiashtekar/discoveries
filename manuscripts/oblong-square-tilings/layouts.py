"""Recover exact placements and classify them modulo the eight square symmetries."""


def canonical(layout, side):
    images=[]
    for swap in (False, True):
        for reflect_x in (False,True):
            for reflect_y in (False,True):
                rows=[]
                for k,x,y,w,h in layout:
                    if swap: x,y,w,h=y,x,h,w
                    if reflect_x: x=side-x-w
                    if reflect_y: y=side-y-h
                    rows.append((k,x,y,w,h))
                images.append(tuple(sorted(rows)))
    return min(images)


def slicing(rectangles):
    if len(rectangles)==1:return True
    for axis in (1,2):
        ends={r[axis]+r[axis+2] for r in rectangles}
        for cut in ends:
            left=tuple(r for r in rectangles if r[axis]+r[axis+2]<=cut)
            right=tuple(r for r in rectangles if r[axis]>=cut)
            if left and right and len(left)+len(right)==len(rectangles):
                if slicing(left) and slicing(right):return True
    return False


def all_layouts(side, labels):
    front=[0]*side
    labels=tuple(labels)
    answers=set()
    def search(free, placed):
        x=min(front)
        if x==side:
            assert not free
            answers.add(canonical(placed,side))
            return
        y=front.index(x)
        for i,k in enumerate(labels):
            if not free>>i&1:continue
            for w,h in ((k,k+1),(k+1,k)):
                if x+w>side or y+h>side or any(a!=x for a in front[y:y+h]):continue
                front[y:y+h]=[x+w]*h
                search(free^(1<<i),placed+[(k,x,y,w,h)])
                front[y:y+h]=[x]*h
    search((1<<len(labels))-1,[])
    return answers


if __name__=='__main__':
    import json
    examples=[(16,[2,3,4,5,6,7,9]),(22,[3,5,6,7,8,9,13]),
              (30,[3,4,5,6,7,10,11,12,18]),(50,[5,6,9,10,12,18,19,20,30])]
    rows=[]
    for s,ks in examples:
        layouts=all_layouts(s,ks)
        cuts=sorted(l for l in layouts if slicing(l))
        rows.append(dict(side=s,labels=ks,layouts_modulo_symmetry=len(layouts),
                         slicing_layouts=len(cuts),example=cuts[0] if cuts else min(layouts)))
    print(json.dumps(rows,indent=2))
