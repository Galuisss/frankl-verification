#!/usr/bin/env python3
"""Replace generated D/B subdivisions by certified shared endpoint bounds."""
from pathlib import Path
from fractions import Fraction
from collections import defaultdict
import argparse
import json
import re
import shutil
import struct

ROOT=Path(__file__).resolve().parents[2]
NODE=r'n(\d+)_(\d+)_(\d+)'
RAT=re.compile(r'\(⟨-?\d+,\d+,by decide,by decide⟩ : ℚ\)')

def rq(q):return f'(⟨{q.numerator},{q.denominator},by decide,by decide⟩ : ℚ)'
def boundary(i):
    s,t=divmod(i,768);y=Fraction(t,768)
    return (s+y*y*(3-2*y))/200

def split_fields(s):
    result=[];start=0;depth=0
    for i,c in enumerate(s):
        if c in '(⟨[{':depth+=1
        elif c in ')⟩]}':depth-=1
        elif c==',' and depth==0:
            result.append(s[start:i]);start=i+1
    result.append(s[start:])
    return result

def deps(span,js):
    result=[False]*6
    for j in js:
        if j==2:result[0]=True
        if j==6:result[:3]=[True]*3
        b=j==10 and not 114<=span<139
        if j in [3,4,7,8] or b:result[3]=True
        if j==4 or b:result[4]=True
        if j in [7,8] or b:result[5]=True
    return result

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--refresh-baseline',action='store_true')
    args=parser.parse_args()
    backup=ROOT/'.lake/component-baseline'
    if args.refresh_baseline and backup.exists():shutil.rmtree(backup)
    if not backup.exists():
        for folder in ['CertificateFeatureChecks','CertificateFeatureReplay']:
            shutil.copytree(ROOT/'Frankl'/folder,backup/folder)
    selected={}
    for line in (ROOT/'certificates/endpoint-selection.tsv').read_text().splitlines():
        r=list(map(int,line.split()))
        selected[r[0]]={4:(r[1],bool(r[2]),0)} if r[6] else {}
        if r[7]:selected[r[0]][10]=(r[3],bool(r[5]),r[4])
    atoms=list(struct.iter_unpack('<III',(ROOT/'Frankl/CertificateRanks/FeatureAtoms.bin').read_bytes()))
    regions=json.loads((ROOT/'certificates/derivative-plan.json').read_text())['regions']
    totals=defaultdict(int)
    for part in range(2):
        source=(backup/'CertificateFeatureChecks'/f'Part{part:03}.lean').read_text()
        totals['remainingNodes']+=len(re.findall(r'^theorem n\d+_\d+_\d+v :',source,re.M))
        totals['remainingComponents']+=len(re.findall(r'^theorem n\d+_\d+_\d+t\d+ :',source,re.M))
    for part in range(2,412):
        first=32*part;last=min(13167,first+32)
        numbers=(backup/'CertificateFeatureChecks'/f'Part{part:03}.lean').read_text().splitlines()
        real=(backup/'CertificateFeatureReplay'/f'Part{part:03}.lean').read_text().splitlines()
        if part in [208,209]:
            numbers=[line for line in numbers if line!=f'import Frankl.CertificateFeatureChecks.Part{part-2:03}']
            real=[line for line in real if line!=f'import Frankl.CertificateFeatureReplay.Part{part-2:03}']
        accepted=defaultdict(list);valid={}
        for line in numbers:
            m=re.match(rf'theorem ({NODE})t(\d+) :',line)
            if m:
                prefix,atom,_,_,j=m.groups();atom,j=int(atom),int(j)
                if j not in selected[atom]:accepted[prefix].append(j)
            m=re.match(rf'theorem ({NODE})v :',line)
            if m:valid[m[1]]=line
        numeric=[]
        for line in numbers:
            m=re.match(rf'(?:noncomputable )?def ({NODE})(p|c) :',line)
            if m:
                prefix,atom,_,_,field=m.groups()
                if not accepted[prefix]:continue
                span=int(re.search(r'\.Valid (\d+)',valid[prefix])[1])
                a,b=RAT.findall(valid[prefix]);d=deps(span,accepted[prefix])
                if field=='p':
                    if not d[3]:line=f'noncomputable def {prefix}p : Box := phiBox (accurateDiagRange {a} {b})'
                    else:line=re.sub(r'^def ','noncomputable def ',line)
                else:
                    fields=split_fields(line.split(' := ⟨',1)[1][:-1])
                    raw=[f'(endpoints {a} {b}).entropy.nonneg',f'(point (({a}+{b})/2)).entropy.nonneg',
                         f'slopeBox (endpoints {a} {b})',f'{prefix}p',f'residualFeatureBox {a} {b} {prefix}p',
                         f'improvementBox (calibratedPiece {span}) (endpoints {a} {b}) {prefix}p']
                    fields=[old if need else expr for old,need,expr in zip(fields,d,raw)]
                    line=f'noncomputable def {prefix}c : FeatureCache := ⟨'+','.join(fields)+'⟩'
                numeric.append(line);continue
            m=re.match(rf'theorem ({NODE})v :',line)
            if m:
                prefix=m[1]
                if not accepted[prefix]:continue
                span=int(re.search(r'\.Valid (\d+)',line)[1]);d=deps(span,accepted[prefix])
                head,body=line.split(' := ⟨',1)
                fields=split_fields(body[:-1]);fields=[old if need else 'rfl' for old,need in zip(fields,d)]
                numeric.append(head+' := ⟨'+','.join(fields)+'⟩');continue
            m=re.match(rf'theorem ({NODE})t(\d+) :',line)
            if m:
                _,atom,_,_,j=m.groups()
                if int(j) in selected[int(atom)]:continue
            numeric.append(line)
        semantic=[];i=0
        while i<len(real):
            line=real[i]
            m=re.match(rf'private theorem ({NODE})j(\d+) :',line)
            if m:
                _,atom,_,_,j=m.groups()
                if int(j) in selected[int(atom)]:i+=2;continue
            semantic.append(line);i+=1
        point_parts=set();region_parts=set();newchecks=[];newreal={}
        for atom in range(first,last):
            left,right,_=atoms[atom];span=left//768;a,b=boundary(left),boundary(right)
            for j,(region,increasing,kind) in selected[atom].items():
                point_parts.update([atom//128,(atom+1)//128]);region_parts.add(region//8)
                inc=str(increasing).lower();output='cachedD' if j==4 else ('cachedW' if kind==1 else 'cachedG')
                L=f'({output} endpointValue{atom})';R=f'({output} endpointValue{atom+1})'
                if j==10:L+='.root';R+='.root'
                checker=f'endpointHull {inc} {L} {R}'
                label=f'endpointPass{atom}_{j}'
                newchecks.append(f'theorem {label} : checkResidualBox ({checker}) (atomLower ⟨{atom},by decide⟩ ⟨{j},by decide⟩) (atomUpper ⟨{atom},by decide⟩ ⟨{j},by decide⟩)=true := by decide +kernel')
                type_=f'SpanFeatureComponent (atomOwner ⟨{atom},by decide⟩) {span} {rq(a)} {rq(b)} ⟨{j},by decide⟩'
                r=regions[region]
                hmono=f'(derivativeRegion{region}.mono_rat (by decide +kernel) (by decide +kernel))'
                if j==4:
                    rule='checked_residual_region_component (by decide +kernel) (by decide +kernel)'
                    bridge='endpoint_residual_check'
                elif kind==1:
                    rule='checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide)'
                    bridge='endpoint_baseline_check'
                else:
                    rule='checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide)'
                    bridge='endpoint_arc_check'
                proof=[f'private theorem n{atom}_0_0j{j} : {type_} := by',f'  apply {rule} {hmono}',
                       f'  exact {bridge} endpointValue{atom}_valid endpointValue{atom+1}_valid {label}']
                newreal.setdefault(atom,[]).extend(proof)
                totals[f'endpoint{j}']+=1
        # Imports precede all options/declarations.
        at=numeric.index('set_option maxHeartbeats 0')
        numeric[at:at]=[f'import Frankl.CertificateEndpointValues.Part{p:03}' for p in sorted(point_parts)]
        at=semantic.index('set_option maxHeartbeats 0')
        semantic[at:at]=(['import Frankl.FeatureResidualReplay','import Frankl.CertificateEndpointChecks'] if newreal else [])+[
            f'import Frankl.CertificateDerivativeRegions.Part{p:03}' for p in sorted(region_parts)]
        numeric[-1:-1]=newchecks
        result=[]
        for line in semantic:
            m=re.match(r'theorem atomReplay(\d+) :',line)
            if m:result.extend(newreal.get(int(m[1]),[]))
            result.append(line)
        (ROOT/'Frankl/CertificateFeatureChecks'/f'Part{part:03}.lean').write_text('\n'.join(numeric)+'\n')
        (ROOT/'Frankl/CertificateFeatureReplay'/f'Part{part:03}.lean').write_text('\n'.join(result)+'\n')
        totals['remainingNodes']+=sum(bool(js) for js in accepted.values())
        totals['remainingComponents']+=sum(map(len,accepted.values()))
    print(dict(totals))
    (ROOT/'certificates/endpoint-replay.json').write_text(json.dumps(dict(totals),separators=(',',':'))+'\n')

if __name__=='__main__':main()
