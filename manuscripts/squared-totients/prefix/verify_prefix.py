"""Independently verify the first 482253 inputs with just the standard library."""
from pathlib import Path
from functools import lru_cache
from math import gcd
from gzip import open as gzopen
from sys import argv

HERE=Path(__file__).resolve().parent
TABLES=(HERE.parent/'witnesses-through-100000.tsv.gz',HERE/'witnesses-100001-482253.tsv.gz')


@lru_cache(maxsize=65536)
def phi(x):
    # Trial division. The generation scripts use a sieve or FLINT.
    k=x
    value=x
    p=2
    while p*p<=k:
        if k%p==0:
            value-=value//p
            while k%p==0:
                k//=p
        p=3 if p==2 else p+2
    if k>1:
        value-=value//k
    return value


def rows(paths):
    for path in paths:
        with gzopen(path,'rt',encoding='ascii') as src:
            for line in src:
                n,m=map(int,line.split())
                yield n,m


def verify(pairs):
    last=0
    for n,m in pairs:
        if n!=last+1 or n>482253:
            raise ValueError(f'Expected row {last+1} through 482253, got {n}')
        if (m!=1523 if n==33 else not 1<=m<=n*n):
            raise ValueError(f'Incorrect witness range at {n}, m={m}')
        if (phi(n)**2 + phi(m)**2) % (n+m):
            raise ValueError(f'Divisibility failed at {n}, m={m}')
        last=n
    if last!=482253:
        raise ValueError(f'Incomplete table ending at {last}')
    # At 33 we also need exclusion. Use the definition of the totient directly.
    def direct(x):
        return sum(gcd(j,x)==1 for j in range(1,x+1))
    a=direct(33)
    hits=[m for m in range(1,1524) if (a*a+direct(m)**2)%(33+m)==0]
    if hits!=[1523]:
        raise ValueError(f'Unexpected direct search result for n=33: {hits}')
    print('Verified consecutive inputs 1 through 482253.')
    print('482252 bounded witnesses. Direct enumeration gives a(33) = 1523.')
    print('The exclusion at 482254 is checked separately.')


if __name__=='__main__':
    verify(rows(argv[1:] or TABLES))
