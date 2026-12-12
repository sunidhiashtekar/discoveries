"""Complete the large-prime case with exact FLINT factorization and divisor enumeration."""
from flint import fmpz
from math import prod, isqrt
from sys import argv

def trial_phi(n):
    k=n; f=n; p=2
    while p*p<=k:
        if k%p==0:
            f-=f//p
            while k%p==0:k//=p
        p=3 if p==2 else p+2
    return f-f//k if k>1 else f

n=int(argv[1])
limit=n*n
phi_n=trial_phi(n)
# The full modulus is kept; no modular cancellation by the cofactor.
def interval_divisors(factors,lo,hi):
    def descend(i,partial):
        if i==len(factors):
            if partial>lo: yield partial
            return
        p,e=factors[i]
        for _ in range(e+1):
            if partial>hi:break
            yield from descend(i+1,partial)
            partial*=p
    return descend(0,1)

tested=0
for t in range(1,n+1):
    f=int(fmpz(t).euler_phi())
    value=(t*phi_n)**2+(f*(n+t))**2
    fs=[(int(p),e) for p,e in fmpz(value).factor()]
    assert prod(p**e for p,e in fs)==value
    assert all(fmpz(p).is_prime() for p,e in fs)
    for d in interval_divisors(fs,n+n*t,limit+n):
        if (d-n)%t:continue
        q=(d-n)//t
        if not fmpz(q).is_prime():continue
        tested+=1
        m=t*q
        if ((f*(q-1))**2+phi_n**2)%d==0:
            assert trial_phi(m)==f*(q-1)
            print('witness',n,m,flush=True)
            raise SystemExit
    if t%50000==0:print('through cofactor',t,flush=True)
print('complete for largest prime >',n,'prime candidates',tested,flush=True)
