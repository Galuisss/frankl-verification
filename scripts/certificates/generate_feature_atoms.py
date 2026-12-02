"""Partition the shared laminar hulls into atoms and check every integer containment."""
from pathlib import Path
import heapq,json,struct

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'Frankl/CertificateRanks'
DATA=ROOT/'certificates'

def main():
    raw=(OUT/'CoarseBoxes.bin').read_bytes()
    records=[struct.unpack_from('<24I',raw,i) for i in range(0,len(raw),96)]
    edges=sorted({0,153600,*range(0,153601,768),*(r[22] for r in records),*(r[23] for r in records)})
    starts=sorted((r[22],i) for i,r in enumerate(records))
    active=set();ends=[];pos=0;atoms=[];cover_counts=[0]*len(records)
    for a,b in zip(edges,edges[1:]):
        while ends and ends[0][0]<=a:
            _,i=heapq.heappop(ends);active.discard(i)
        while pos<len(starts) and starts[pos][0]<=a:
            _,i=starts[pos];active.add(i);heapq.heappush(ends,(records[i][23],i));pos+=1
        assert active,(a,b)
        owner=min(active,key=lambda i:(records[i][23]-records[i][22],i))
        m=records[owner];atom=len(atoms);atoms.append((a,b,owner))
        assert a//768==(b-1)//768
        for i in active:
            r=records[i]
            assert r[22]<=a<b<=r[23]
            assert all(r[j]<=m[j] and m[j+11]<=r[j+11] for j in range(11)),(i,owner)
            cover_counts[i]+=1
    with (OUT/'FeatureAtoms.bin').open('wb') as stream:
        for atom in atoms:stream.write(struct.pack('<III',*atom))
    meta=dict(atoms=len(atoms),boxes=len(records),inclusions=sum(cover_counts),
              meanMultiplicity=sum(cover_counts)/len(atoms),maxRecordAtoms=max(cover_counts))
    (DATA/'feature-atoms.json').write_text(json.dumps(meta,separators=(',',':'))+'\n')
    print(meta)

if __name__=='__main__':main()
