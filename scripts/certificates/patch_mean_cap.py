"""Apply and independently check rational mean-multiplier proposals with M1 ≤ 2.260333."""
from pathlib import Path
from fractions import Fraction
import json
import numpy as np
from flint import arb
from check_rank import SCALE,M,Q,L,floor_lower
from check_rank import exact
from verify_manuscript import coefficients

ROOT=Path(__file__).resolve().parents[2]
DATA=ROOT/'certificates'
CAP=2260333

def apply_patches():
    records=json.loads((DATA/'planes.json').read_text())
    patches=json.loads((DATA/'mean-cap-patches.json').read_text())
    low=np.fromfile(DATA/'features-lower.bin',dtype='<i4').reshape(-1,11)
    high=np.fromfile(DATA/'features-upper.bin',dtype='<i4').reshape(-1,11)
    edges=[Fraction(41,320)]
    for a,b,n in [(edges[0],Fraction(83,100),28),(Fraction(83,100),Fraction(997,1000),144),(Fraction(997,1000),Fraction(1),1)]:
        for j in range(1,n+1):edges.append(Fraction(round(((n-j)*a+j*b)/n*SCALE),SCALE))
    edges=list(map(exact,edges))
    z,mu,lam,eps=map(exact,['.17','3.917801','2.73024','.001636'])
    constants=[z,mu,lam,M-eps,M,Q*L]
    for patch in patches:
        j,i=patch['rank'],patch['cell']
        ints=patch['multipliers'];assert ints[0]<=CAP and min(ints[1:])>=0 and ints[4]+ints[5]<=3917801
        v=[arb(t)/10**6 for t in ints]
        u,d=arb(patch['u'])/10**6,arb(patch['v'])/10**6
        weight=(1-arb(j)/24)/2+v[5]
        v+=[v[4]*u,v[4]*u*u,weight*d,weight*d*d]
        co=coefficients(arb(j)/24,edges[i],edges[i+1],v,constants)
        c=np.array([floor_lower(x*10**8) for x in co],dtype=np.int64)
        assert c.tolist()==patch['coefficients'],(j,i,'coefficient mismatch')
        value=int((low@c.clip(0)+high@c.clip(max=0)).min())
        assert value==patch['bound'],(j,i,'bound mismatch')
        records[j*173+i]=patch
    assert all(r['multipliers'][0]<=CAP for r in records)
    levels=[min(r['bound'] for r in records if r['rank']==j) for j in range(25)]
    targets=dict(json.loads((DATA/'inputs.json').read_text())['ranks'])
    assert all(levels[j]>=targets[j]*10**8 for j in range(25))
    result=Fraction(2*sum(levels)-levels[0]-levels[-1],48*10**15)
    (DATA/'planes.json').write_text(json.dumps(records,separators=(',',':'))+'\n')
    (DATA/'levels.json').write_text(json.dumps(levels)+'\n')
    print('Checked capped planes',len(patches),'all 4325 means ≤',Fraction(CAP,10**6),'rank mean',result,flush=True)
    return levels

if __name__=='__main__':apply_patches()
