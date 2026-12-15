"""Recompute the finite evidence. The direct path needs no Python packages."""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, os, subprocess, sys

HERE = Path(__file__).resolve().parent
N, M, CUT = 482254, 249278581071, 500000
F, H = 241126, 145576968768
Q = M//(CUT+1)
HIT = [(M,H)]
MASK = (1 << 64)-1

def check(ok, detail):
    if not ok:
        raise ValueError(detail)

def execute(*args):
    return subprocess.check_output(list(map(str,args)),cwd=HERE,text=True)

def hits(log):
    return sorted((int(row[1]),int(row[-1])) for row in
                  map(str.split,log.splitlines()) if row[0]=='witness')

def record(log,name='complete'):
    rows=[row[1:] for row in map(str.split,log.splitlines()) if row[0]==name]
    check(len(rows)==1,(name,log))
    return list(map(int,rows[0]))

def compare(log, name):
    check(log == (HERE/'checks'/(name+'.log')).read_text(),(name,log))
    print('Reproduced',name,log.splitlines()[-1],flush=True)

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

def certificate():
    check(N==2*241127 and M==9*13*23*127*729403, "factor products")
    check(all(map(prime,(2,3,13,23,127,241127,729403))), "prime factors")
    check(F==241127-1 and H==6*12*22*126*729402, "totients")
    check(F*F+H*H==85015779316*(M+N) and M-N*N==16709660555,"witness")
    check(CUT*CUT>M and Q==498556,"split")
    check((N+1)**2+F*F==290711632901 and prime(290711632901)
          and 290711632901-N==89*3266417423,"prime obstruction")
    print('Exact arithmetic and prime obstruction passed.',flush=True)

@lru_cache(maxsize=None)
def phi(n):
    return sum(gcd(n,x)==1 for x in range(1,n+1))

def small(b,flint):
    # Include endpoints, the root, powers, a split exactly at sqrt(cap),
    # an empty large-prime branch, and inputs sharing a factor with t.
    for n,cap,c in ((1,4,2),(2,9,3),(4,16,4),(7,130,16),(33,1522,40),
                    (33,1523,40),(35,1225,35),(37,1369,37),(167,1700,44),
                    (22,154,154),(99,4096,64),(210,2000,47)):
        primes=[q for q in range(c+1,cap+1) if prime(q)]
        large={q*t for q in primes for t in range(1,cap//q+1)}
        smallset=set(range(1,cap+1))-large
        truth=[(m,phi(m)) for m in range(1,cap+1)
               if (phi(m)**2+phi(n)**2)%(m+n)==0]
        s=execute(b/'smooth',n,cap,c,2)
        p=execute(b/'prime_scan',n,cap,c,2)
        d=execute(b/'interval',n,1,cap,2)
        v=execute(b/'coverage',cap,c)
        check(record(s)==[n,cap,c,len(smallset),sum(smallset),len(hits(s))],s)
        check(record(p)==[n,cap,c,len(primes),len(large),sum(large),len(hits(p))],p)
        check(record(v,'smooth')==[len(smallset),sum(smallset)]
              and record(v,'large')==[len(large),sum(large)],v)
        check(record(d)==[n,1,cap,phi(n),cap,sum(map(phi,range(1,cap+1))),len(truth)],d)
        check(hits(d)==sorted(hits(s)+hits(p))==truth,(n,truth,s,p,d))
        check(all(m in large for m,h in hits(p)),p)
        if flint and cap>c:
            f=execute(sys.executable,'-B','cofactors.py',n,cap,1,cap//(c+1))
            expected=sorted((t*q,phi(t*q)) for t in range(1,cap//(c+1)+1)
                            for q in range(2,cap//t+1)
                            if prime(q) and t%q and (t*q,phi(t*q)) in truth)
            check(hits(f)==expected,(f,expected))
    print('12 controls passed against direct coprime counts.',flush=True)

def cofactor_run():
    z=execute(sys.executable,'-B','cofactors.py',N,M,1,Q)
    check(record(z)==[N,M,1,Q,Q,8958393,8,1] and hits(z)==HIT,z)
    compare(z,'large')

def run_all(b,args):
    t=args.threads
    v=execute(b/'coverage',M,CUT)
    check(record(v,'all')==[M,(M*(M+1)//2)&MASK],v)
    compare(v,'coverage')
    s=execute(b/'smooth',N,M,CUT,t)
    a=record(s)
    check(a==[N,M,CUT,80759581758,6404034845184642672,0] and hits(s)==[],s)
    check(record(v,'smooth')==a[3:5],v)
    compare(s,'smooth')
    p=execute(b/'prime_scan',N,M,CUT,t)
    z=record(p)
    check(z==[N,M,CUT,record(v,'primes')[0]-sum(map(prime,range(2,CUT+1))),
             M-a[3],((M*(M+1)//2)-a[4])&MASK,1],p)
    check(record(v,'large')==z[4:6] and hits(p)==HIT,p)
    compare(p,'primes')
    d=execute(b/'interval',N,N*N+1,M,t)
    check(record(d)==[N,N*N+1,M,F,M-N*N,12394802279744286238,1] and hits(d)==HIT,d)
    compare(d,'interval')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true',help='perform both disjoint scans and the direct interval check')
    ap.add_argument('--flint',action='store_true',help='also verify the divisor method with python-flint 0.9.0')
    ap.add_argument('--threads',type=int,choices=range(1,17),default=4)
    args=ap.parse_args()
    certificate()
    compare(execute(sys.executable,'-B','prefix/verify_prefix.py'),'prefix')
    with TemporaryDirectory() as tmp:
        b=Path(tmp)
        for name in ('coverage','smooth','prime_scan','interval'):
            execute(os.environ.get('CXX','c++'),'-std=c++17','-O3','-pthread',name+'.cpp','-o',b/name)
        small(b,args.flint)
        if args.full:
            with ThreadPoolExecutor(max_workers=1) as pool:
                extra=pool.submit(cofactor_run) if args.flint else None
                run_all(b,args)
                if extra: extra.result()
            print('Full finite search passed. The only hit at N through M is M.')
        else:
            print('Quick checks passed. Use --full to check minimality at N.')

if __name__=='__main__':
    main()
