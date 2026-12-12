"""Independent integer verification for the proposed exception to A248035.

Run with --full for the exhaustive exclusion. No saved log is used as a premise.
"""
from pathlib import Path
from math import isqrt
from tempfile import TemporaryDirectory
from subprocess import check_output,run
from sys import executable
import argparse,os
from verify import totient

BASE=Path(__file__).resolve().parent
N=482254
M=7657568896948


def prime(n):
    return n>1 and all(n%p for p in range(2,isqrt(n)+1))


def require(condition,msg):
    if not condition: raise ValueError(msg)


def basic():
    require(N==2*241127 and prime(241127) and prime(120563),'safe prime')
    require(M==4*8563*223565599 and prime(8563) and prime(223565599),'factorization')
    a,b=totient(N),totient(M)
    require((a,b)==(241126,3828337300152),'totients')
    require(N*N==232568920516<M,'bound')
    require(divmod(a*a+b*b,M+N)==(1913944981490,0),'witness')
    D=(N+1)**2+a*a
    require(D==290711632901 and prime(D) and D-N==89*3266417423,'no prime witness')
    require(N**2//12001==19379128<2**32 and 2*N**4<2**128,'ranges')
    print('Above-bound witness, prime obstruction and integer ranges passed.',flush=True)


def run_case(cmd,n,mode,cut=12):
    args=[*cmd,str(n)]+([str(cut)] if mode=='small' else [])
    lines=check_output(args,cwd=BASE,text=True).strip().splitlines()
    require(lines,'missing output')
    if n in [35,37,167]:
        tag,k,m=lines[-1].split()
        m=int(m)
        require(tag=='witness' and int(k)==n and 1<=m<=n*n and
                (totient(n)**2+totient(m)**2)%(m+n)==0,'positive control')
        return
    if mode=='small':
        require(lines[-1]==f'complete for largest prime <= {n}','small factor check')
        if n==N: require(lines[0]=='small class checked 19591896979','smooth count')
    else:
        count=0 if n==N else 6
        require(lines[-1]==f'complete for largest prime > {n} prime candidates {count}','large factor check')
    print(lines[-1],flush=True)


def main():
    if not __debug__:raise RuntimeError('Run Python without -O')
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    basic()
    run([executable,'-B','verify.py'],check=True,cwd=BASE)
    with TemporaryDirectory() as td:
        binpath=str(Path(td)/'check')
        run([os.getenv('CXX','c++'),'-std=c++17','-O3','check_small_prime_factors.cpp','-o',binpath],cwd=BASE,check=True)
        large=[executable,'-B','check_large_prime_factor.py']
        for n in (33,35,37,167):
            run_case([binpath],n,'small')
            run_case(large,n,'large')
        print('Both controls passed for each n in 33, 35, 37, 167.',flush=True)
        if args.full:
            run_case(large,N,'large')
            run_case([binpath],N,'small',12000)
            print('Both exhaustive checks completed. No bounded witness.',flush=True)
        else:
            print('Quick checks only. Use --full for the exhaustive exclusion.',flush=True)


if __name__=='__main__':main()
