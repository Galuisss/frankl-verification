"""Kernel-check catalogue membership proofs along one rank parity chain."""
import argparse
import os
from pathlib import Path
import subprocess
import time

ROOT=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--parity',type=int,choices=[0,1],required=True)
parser.add_argument('--start',type=int)
args=parser.parse_args()
env=os.environ.copy()
env['LEAN_PATH']=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=ROOT,text=True).strip()
lean=subprocess.check_output(['lake','env','which','lean'],cwd=ROOT,text=True).strip()
out=ROOT/'.lake/build/lib/lean/Frankl/CertificateMembership'
logs=ROOT/'.lake/membership-kernel';out.mkdir(parents=True,exist_ok=True);logs.mkdir(exist_ok=True)
started=time.time()
for i in range(args.parity if args.start is None else args.start,25,2):
    dependency=ROOT/f'.lake/build/lib/lean/Frankl/CertificateCoefficientData/Rank{i:02d}.olean'
    if not dependency.exists():print(f'Waiting for coefficient rank {i:02d}',flush=True)
    while not dependency.exists():time.sleep(2)
    source=ROOT/f'Frankl/CertificateMembership/Rank{i:02d}.lean'
    with (logs/f'Rank{i:02d}.log').open('w') as stream:
        subprocess.run([lean,'-j2','-o',str(out/f'Rank{i:02d}.olean'),str(source)],cwd=ROOT,env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
    print(f'Membership checks passed rank {i:02d}; elapsed {time.time()-started:.1f}s',flush=True)
