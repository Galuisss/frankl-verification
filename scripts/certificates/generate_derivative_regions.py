#!/usr/bin/env python3
"""Compose signed derivative cells into real monotonicity regions."""
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[2]

def rq(q):return f'(⟨{q[0]},{q[1]},by decide,by decide⟩ : ℚ)'
def name(region,node):return f'derivativeNode{region}_{node["depth"]}_{node["address"]}'
def cells(node):
    if 'cell' in node:return [node['cell']]
    return [i for child in node['children'] for i in cells(child)]
def emit(region,node,kind):
    inc=str(node['sign']).lower();a,b=rq(node['a']),rq(node['b'])
    goal=f'BoolMonotoneOn (derivativeFunction ⟨{kind},by decide⟩) ({a}:ℝ) ({b}:ℝ) {inc}'
    body=[]
    if 'children' in node:
        for c in node['children']:body+=emit(region,c,kind)
        l,r=node['children']
        term=f'BoolMonotoneOn.join {name(region,l)} {name(region,r)}'
    else:
        i=node['cell']
        term=f'checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell{i}_eq derivativeCell{i}_sign'
    body += [f'private theorem {name(region,node)} : {goal} :=\n  {term}\n']
    return body

def main():
    plan=json.loads((ROOT/'certificates/derivative-plan.json').read_text())
    regions=plan['regions'];output=ROOT/'Frankl/CertificateDerivativeRegions';output.mkdir(exist_ok=True)
    for part in range((len(regions)+7)//8):
        selection=list(enumerate(regions))[8*part:8*part+8]
        deps=sorted({cell//64 for _,r in selection for cell in cells(r)})
        src=['import Frankl.CertificateDerivativeSound']
        if part>=2:src += [f'import Frankl.CertificateDerivativeRegions.Part{part-2:03}']
        src += [f'import Frankl.CertificateDerivativeCells.Part{p:03}' for p in deps]
        src += ['set_option maxHeartbeats 0','set_option maxRecDepth 100000',
                'namespace Frankl.CertificateFeature','open Frankl.Numerics']
        for region,r in selection:
            src+=emit(region,r,r['kind'])
            inc=str(r['sign']).lower();a,b=rq(r['a']),rq(r['b'])
            src += [f'theorem derivativeRegion{region} : BoolMonotoneOn (derivativeFunction ⟨{r["kind"]},by decide⟩) ({a}:ℝ) ({b}:ℝ) {inc} :=\n  {name(region,r)}\n']
        (output/f'Part{part:03}.lean').write_text('\n'.join(src)+'\nend Frankl.CertificateFeature\n')
    print('region proof parts',(len(regions)+7)//8)

if __name__=='__main__':main()
