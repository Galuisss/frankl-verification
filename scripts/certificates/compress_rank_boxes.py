"""Compress the integer box test into binary covers of the ordered feature boxes."""
from pathlib import Path
import json
import struct
import numpy as np

ROOT=Path(__file__).resolve().parents[2]
DATA=ROOT/'certificates'

def main():
    low=np.fromfile(DATA/'features-lower.bin',dtype='<i4').reshape(-1,11)
    high=np.fromfile(DATA/'features-upper.bin',dtype='<i4').reshape(-1,11)
    n=len(low);size=1
    while size<n:size*=2
    lower=np.full((2*size,11),2**30,dtype=np.int64)
    upper=np.zeros((2*size,11),dtype=np.int64)
    lower[size:size+n]=low;upper[size:size+n]=high
    for i in range(size-1,0,-1):
        lower[i]=np.minimum(lower[2*i],lower[2*i+1])
        upper[i]=np.maximum(upper[2*i],upper[2*i+1])
    records=json.loads((DATA/'planes.json').read_text())
    targets=dict(json.loads((DATA/'inputs.json').read_text())['ranks'])
    covers=[];used=set()
    for i,plane in enumerate(records):
        c=np.array(plane['coefficients'],dtype=np.int64)
        cp,cn=c.clip(0),c.clip(max=0)
        target=targets[plane['rank']]*10**8
        pending=[(1,0,size)];accepted=[]
        while pending:
            node,a,b=pending.pop()
            if a>=n:continue
            value=int(lower[node]@cp+upper[node]@cn)
            if value>=target:
                accepted.append((a,min(n,b),node))
                used.add(node)
            else:
                assert b-a>1,(i,node,value,target)
                mid=(a+b)//2
                pending.extend([(2*node+1,mid,b),(2*node,a,mid)])
        covers.append(accepted)
        if i%173==172:print('rank',plane['rank'],'leaves',sum(map(len,covers[-173:])),flush=True)
    # Each leaf references its location in the ordered feature table and a shared enclosure.
    used=sorted(used);index={v:i for i,v in enumerate(used)}
    with (DATA/'cover-boxes.bin').open('wb') as stream:
        for node in used:
            stream.write(struct.pack('<22i',*lower[node],*upper[node]))
    with (DATA/'cover-indices.bin').open('wb') as stream:
        for cover in covers:
            stream.write(struct.pack('<I',len(cover)))
            for a,b,node in cover:stream.write(struct.pack('<III',a,b,index[node]))
    with (DATA/'cover-planes.bin').open('wb') as stream:
        for plane in records:stream.write(struct.pack('<11q',*plane['coefficients']))
    meta=dict(features=n,coordinates=11,planes=len(records),boxes=len(used),
              leaves=sum(map(len,covers)),ranks=targets,
              byteOrder='little',boxIntegerBytes=4,planeIntegerBytes=8)
    (DATA/'cover.json').write_text(json.dumps(meta,separators=(',',':'))+'\n')
    print(meta,flush=True)

if __name__=='__main__':main()
