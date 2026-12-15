"""Exhaust every m=t*q <= cap with t <= stop, q prime, q not dividing t.
Run with python-flint 0.9.0, specifying n, cap, first t, last t.
"""
from flint import fmpz
from math import gcd,prod
import sys

def solve(n,cap,low,stop):
    fn = int(fmpz(n).euler_phi())
    counts = [0]*4
    for t in range(low,stop+1):
        g = gcd(t,n)
        a, b = n//g,t//g
        ft = int(fmpz(t).euler_phi())
        c = (b*fn)**2+(ft*(a+b))**2
        while (z:=gcd(c,b))>1:
            c//=z
        factors = [(int(p),e) for p,e in fmpz(c).factor()]
        if prod(p**e for p,e in factors)!=c or not all(fmpz(p).is_prime() for p,e in factors):
            raise ArithmeticError(t)
        counts[0]+=1
        divs=[1]
        limit=(n+cap)//g
        for p,e in sorted(factors):
            if p>limit:continue
            prev=divs.copy()
            z=1
            for _ in range(e):
                z*=p
                if z>limit: break
                hi=limit//z
                divs.extend(x*z for x in prev if x<=hi)
        counts[1]+=len(divs)
        for d in divs:
            if d<=a or (d-a)%b:continue
            q=(d-a)//b
            if q<2 or t%q==0 or not fmpz(q).is_prime(): continue
            counts[2]+=1
            m=t*q
            if (fn*fn+(ft*(q-1))**2)%(n+m)==0:
                counts[3]+=1
                print('witness',m,t,q,ft*(q-1),flush=True)
        if t%250000==0: print('through',t,*counts,flush=True)
    print('complete',n,cap,low,stop,*counts,flush=True)

if __name__=='__main__':
    solve(*map(int,sys.argv[1:]))
