"""Check the six residual inventories, the source geometry and exact searches."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile


def check_board(rows,w,h):
    board=[0]*h
    labels=set()
    for k,x,y,a,b in rows:
        assert k not in labels and sorted((a,b))==[k,k+1]
        labels.add(k)
        assert 0<=x<=w-a and 0<=y<=h-b
        bits=((1<<a)-1)<<x
        for j in range(y,y+b):
            assert not board[j]&bits
            board[j]|=bits
    assert all(r==(1<<w)-1 for r in board)
    return labels


def source_cases(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest()=='7d1e2d29c35a666ac6b342899789e8b393e20e28d66a9a48b95b1d26b1a85da8'
    with ZipFile(path) as z:
        square=json.loads(z.read('mo-314229-evidence/round3-simultaneous/small-96.json'))
        fixed=check_board([(k,x,y,w,h) for x,y,w,h,k in square['xywh_k']],96,96)
        lines=z.read('mo-314229-evidence/round4-194/strip-13-14-geometry.log').decode().splitlines()
    for i,line in enumerate(lines):
        header,geometry,_=line.split(' / ')
        height,*strip_labels=map(int,header.split())
        coords=[tuple(map(int,f.split(','))) for f in geometry.split() if ',' in f]
        cross=194-height
        strip=check_board([(k,x,y-cross,w,h) for k,x,y,w,h in coords],194,height)
        assert set(strip_labels)==strip and not fixed&strip
        yield i,[194,cross,*sorted(set(range(1,52))-fixed-strip)]


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--archive',type=Path)
    ap.add_argument('--solver',type=Path)
    ap.add_argument('--case',type=int,choices=range(6))
    args=ap.parse_args()
    rows=json.loads(Path(__file__).with_name('fixed-strip-results.json').read_text())
    if args.archive:
        assert list(source_cases(args.archive))==[(r['archive_index'],r['complement']) for r in rows]
        print('Checked all six residual inventories against the original layouts.')
    for r in rows:
        i=r['archive_index']
        if args.case is not None and i!=args.case:continue
        w,h,*ks=r['complement']
        assert len(ks)==len(set(ks)) and sum(k*(k+1) for k in ks)==w*h
        assert re.fullmatch(r'EXHAUSTED events \d+ projections 0 lift nodes 0 initial profiles visited \d+',r['result'][-1])
        if args.solver:
            opts=['pure'] if i==4 else ['row','20']
            run=subprocess.run([str(args.solver.resolve()),'5000000000','1','0',*opts],
                               input=' '.join(map(str,[w,h,*ks])),text=True,capture_output=True,check=True)
            assert run.stdout.splitlines()==r['result'],(i,run.stdout)
        print(i,w,h,len(ks),r['result'][-1])


if __name__=='__main__':
    main()
