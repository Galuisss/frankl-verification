#!/usr/bin/env python3
"""Regenerate the continuous feature certificate and its kernel replay sources."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[2]
ENV={**os.environ,'LEAN_NUM_THREADS':'1'}

def run(*args,output=None):
    subprocess.run(args,cwd=ROOT,env=ENV,stdout=output,check=True)

def lean(script,*args,output=None):
    run('lake','env','lean','-j1','--run',f'scripts/certificates/{script}.lean',*map(str,args),output=output)

def main():
    run('lake','build','Frankl.CertificateEndpointCache','Frankl.CertificateCoarseBoxes','Frankl.CertificateLateSubset')
    run(sys.executable,'scripts/certificates/generate_active_sets.py')
    with (ROOT/'.lake/component-replay-generate.log').open('w') as output:
        lean('GenerateComponentReplay','batch',0,412,32,output=output)
    text=(ROOT/'.lake/component-replay-generate.log').read_text()
    rows=re.findall(r'DONE (\d+) (\d+) nodes (\d+) components (\d+) caches (\d+) fallbacks (\d+)',text)
    metadata={'atoms':sum(int(r[1])-int(r[0]) for r in rows),'parts':len(rows)}
    metadata.update(zip(['nodes','components','caches','fallbacks'],[sum(int(r[j]) for r in rows) for j in range(2,6)]))
    (ROOT/'certificates/component-replay.json').write_text(json.dumps(metadata,separators=(',',':'))+'\n')
    run(sys.executable,'scripts/certificates/finish_component_replay.py')
    lean('SurveyFeatureDerivatives',16,'.lake/feature-derivatives.txt')
    run(sys.executable,'scripts/certificates/generate_derivative_plan.py')
    lean('GenerateDerivativeCells')
    run(sys.executable,'scripts/certificates/generate_derivative_regions.py')
    lean('GenerateEndpointValues')
    lean('SelectEndpointReplay')
    run(sys.executable,'scripts/certificates/upgrade_endpoint_replay.py','--refresh-baseline')

if __name__=='__main__':main()
