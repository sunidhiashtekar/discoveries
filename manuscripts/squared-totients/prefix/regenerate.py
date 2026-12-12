"""Rebuild the second table in a temporary directory, then verify the prefix."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import executable
import os, gzip, hashlib
from verify_prefix import verify, rows, HERE, TABLES


def main():
    with TemporaryDirectory() as tmp:
        path=Path(tmp)
        scan=path/'first'
        a=path/'scan.txt'
        b=path/'cofactors.txt'
        run([os.getenv('CXX','c++'),'-O3','-std=c++17',HERE/'first_witness.cpp','-o',scan],check=True)
        run([scan,'100001','482253','1000000',a],check=True)
        with b.open('w') as out:
            run([executable,'-B',HERE/'cofactor.py',a,'1','450000'],check=True,stdout=out)
        found={}
        for src in [a,b]:
            with src.open() as f:
                for line in f:
                    n,m=map(int,line.split())
                    if m:
                        if n in found: raise ValueError(f'Duplicate row {n}')
                        found[n]=m
            print('After',src.name,len(found),'additional witnesses',flush=True)
        raw=''.join(f'{n}\t{found[n]}\n' for n in sorted(found)).encode('ascii')
        generated=path/'rebuilt.tsv.gz'
        generated.write_bytes(gzip.compress(raw,mtime=0))
        verify(rows([TABLES[0],generated]))
        print('SHA256 of uncompressed second table',hashlib.sha256(raw).hexdigest())
        print('Same witnesses as stored:', raw==gzip.decompress(TABLES[1].read_bytes()))


if __name__=='__main__': main()
