#!/usr/bin/env python3
"""Select signed derivative trees used by the typed feature atoms."""
from fractions import Fraction
from pathlib import Path
import json
import struct

ROOT=Path(__file__).resolve().parents[2]

def boundary(i):
    span,part=divmod(i,768)
    y=Fraction(part,768)
    return (span+y*y*(3-2*y))/200

def main():
    groups={}
    for line in (ROOT/'.lake/feature-derivatives.txt').read_text().splitlines():
        r=line.split();kind,span,depth,address=map(int,r[1:5])
        a=Fraction(int(r[5]),int(r[6]));b=Fraction(int(r[7]),int(r[8]))
        sign=(r[9]=='true') if r[0]=='L' else None
        groups.setdefault((kind,span),{})[depth,address]=(a,b,sign)
    def visit(group,depth,address):
        key=(depth,address)
        if key in group:
            a,b,sign=group[key]
            node={'depth':depth,'address':address,'a':[a.numerator,a.denominator],
                  'b':[b.numerator,b.denominator],'sign':sign}
            return sign,[node] if sign is not None else []
        sl,rl=visit(group,depth+1,2*address)
        sr,rr=visit(group,depth+1,2*address+1)
        if sl is not None and sl==sr:
            return sl,[{'depth':depth,'address':address,'a':rl[0]['a'],'b':rr[-1]['b'],
                        'sign':sl,'children':[rl[0],rr[0]]}]
        return None,rl+rr
    regions=[]
    for (kind,span),group in sorted(groups.items()):
        for r in visit(group,0,0)[1]:
            r.update(kind=kind,span=span)
            regions.append(r)
    atoms=list(struct.iter_unpack('<III',(ROOT/'Frankl/CertificateRanks/FeatureAtoms.bin').read_bytes()))
    maps=[[] for _ in range(3)];used=set()
    for left,right,_ in atoms:
        a,b=boundary(left),boundary(right)
        for kind in range(3):
            found=next((i for i,r in enumerate(regions) if r['kind']==kind
                        and Fraction(*r['a'])<=a and b<=Fraction(*r['b'])),None)
            maps[kind].append(found)
            if found is not None:used.add(found)
    selected=[r for i,r in enumerate(regions) if i in used]
    renumber={old:new for new,old in enumerate(sorted(used))}
    maps=[[None if i is None else renumber[i] for i in row] for row in maps]
    cells=[]
    def record_cells(r,kind,span):
        if 'children' not in r:
            r['cell']=len(cells)
            cells.append(dict(r,kind=kind,span=span))
        else:
            for child in r['children']:record_cells(child,kind,span)
    for r in selected:record_cells(r,r['kind'],r['span'])
    with (ROOT/'certificates/atom-derivative-regions.tsv').open('w') as out:
        for atom in range(len(atoms)):
            d=maps[0][atom];w=maps[1][atom];k=maps[2][atom]
            b=w if w is not None else k
            ds=int(selected[d]['sign']) if d is not None else 0
            bs=int(selected[b]['sign']) if b is not None else 0
            bk=selected[b]['kind'] if b is not None else 0
            out.write(f'{atom}\t{d if d is not None else -1}\t{ds}\t{b if b is not None else -1}\t{bk}\t{bs}\n')
    (ROOT/'certificates/derivative-plan.json').write_text(json.dumps({'regions':selected,'atomRegions':maps},separators=(',',':'))+'\n')
    with (ROOT/'certificates/derivative-cells.tsv').open('w') as out:
        for i,r in enumerate(cells):
            fields=[i,r['kind'],r['span'],r['depth'],r['address'],*r['a'],*r['b'],int(r['sign'])]
            out.write('\t'.join(map(str,fields))+'\n')
    print('regions',len(selected),'cells',len(cells),'covered',[sum(i is not None for i in row) for row in maps])

if __name__=='__main__':main()
