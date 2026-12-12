"""Find positive witnesses by trying a few small cofactors t of m = tq.
Missing rows say nothing about existence. Verify every output independently.
"""
import sys
from math import gcd
from flint import fmpz


def find(n,fn,t,ft):
    # A necessary divisor after multiplying by (t/g)^2 and reducing mod
    # d = (n+tq)/g. The final divisibility test uses the original modulus.
    g=gcd(n,t)
    a=n//g
    b=t//g
    z=(b*fn)**2+(ft*(a+b))**2
    while (r:=gcd(z,b))>1:
        z//=r
    lim=(n*n+n)//g
    divs=[1]
    for p,e in fmpz(z).factor():
        p=int(p)
        if p>lim: continue
        old=divs[:]
        for j in range(1,e+1):
            r=p**j
            if r>lim:break
            divs.extend(w*r for w in old if w<=lim//r)
    for d in divs:
        if d<=a or (d-a)%b:continue
        q=(d-a)//b
        if q<2 or t%q==0:continue
        m=t*q
        if (fn**2+(ft*(q-1))**2)%(m+n)==0 and fmpz(q).is_prime():
            return m
    return 0


def main():
    src,lo,hi=sys.argv[1:]
    with open(src) as stream:
        pending={n:int(fmpz(n).euler_phi()) for n,m in (map(int,line.split()) for line in stream) if not m}
    for t in range(int(lo),int(hi)+1):
        ft=int(fmpz(t).euler_phi())
        for n in list(pending):
            m=find(n,pending[n],t,ft)
            if m:
                print(n,m,flush=True)
                del pending[n]
        if not pending:break
        if t & (t-1)==0:print(t,len(pending),file=sys.stderr,flush=True)
    for n in pending:print(n,0)

if __name__=="__main__": main()
