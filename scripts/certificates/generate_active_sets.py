#!/usr/bin/env python3
"""Export shared active potential lists and kernel dominance certificates."""
from pathlib import Path
import os
import subprocess

ROOT = Path(__file__).resolve().parents[2]

def main():
    temporary = ROOT / '.lake' / 'feature-active-sets-generated.lean'
    subprocess.run(['lake', 'env', 'lean', '-j1', '--run',
        'scripts/certificates/GenerateActiveSets.lean', '0', '200', str(temporary)],
        cwd=ROOT, env={**os.environ, 'LEAN_NUM_THREADS':'1'}, check=True)
    lines = temporary.read_text().splitlines()
    data = ['import Mathlib.Data.List.Defs', 'namespace Frankl.CertificateFeature']
    data += [line for line in lines if line.startswith('def activeNodes')]
    data += ['end Frankl.CertificateFeature']
    (ROOT/'Frankl/CertificateActiveNodes.lean').write_text('\n'.join(data)+'\n')
    output = ROOT/'Frankl/CertificateActiveSets'
    output.mkdir(exist_ok=True)
    for part in range(50):
        body = lines[5+16*part:5+16*(part+1)]
        body = [line for line in body if not line.startswith('def activeNodes')]
        header = ['import Frankl.CertificateLateSubset','import Frankl.CertificateActiveNodes']
        if part >= 2:
            header.append(f'import Frankl.CertificateActiveSets.Part{part-2:03}')
        header += lines[1:5]
        (output/f'Part{part:03}.lean').write_text('\n'.join(header+body+['end Frankl.CertificateFeature'])+'\n')

if __name__=='__main__':
    main()
