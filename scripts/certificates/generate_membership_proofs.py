"""Expose shared coarse boxes and certify membership of every embedded rank record."""
from pathlib import Path
import json,struct

ROOT=Path(__file__).resolve().parents[2]
DATA=ROOT/'certificates'
OUT=ROOT/'Frankl/CertificateMembership'
OUT.mkdir(exist_ok=True)

def main():
    count=json.loads((DATA/'cover.json').read_text())['boxes']
    boxes=(DATA/'cover-boxes.bin').read_bytes()
    addresses=[None]*count;indices=[]
    with (DATA/'cover-indices.bin').open('rb') as stream:
        for _ in range(4325):
            n=struct.unpack('<I',stream.read(4))[0];row=[]
            for _ in range(n):
                a,b,index=struct.unpack('<III',stream.read(12));row.append(index)
                if addresses[index] is not None:assert addresses[index]==(a,b)
                addresses[index]=(a,b)
            indices.append(row)
    with (ROOT/'Frankl/CertificateRanks/CoarseBoxes.bin').open('wb') as stream:
        for i,(a,b) in enumerate(addresses):
            stream.write(boxes[88*i:88*(i+1)]+struct.pack('<II',a,b))
    for rank in range(25):
        blob=bytearray();entries=[];proofs=[]
        for cell,row in enumerate(indices[rank*173:(rank+1)*173]):
            name=f'cell{cell:03d}';n=len(row)
            blob+=b''.join(struct.pack('<I',i) for i in row)
            entries.append(f'  {name}HullIndices : {4*n}')
            proofs.append(f'''theorem {name}Membership : CatalogueMembership {n} {name}Rows {name}HullIndices := by
  unfold CatalogueMembership
  decide +kernel

theorem {name}Rows_catalogue {{row : ℕ}}
    (hr : row ∈ packedRecords 768 {name}Certificate.rows {name}Certificate.data) :
    ∃ i : Fin 26161, row = coarseRecord i :=
  {name}Membership.exists hr
''')
        (ROOT/f'Frankl/CertificateRanks/MembershipRank{rank:02d}.bin').write_bytes(blob)
        s=f'''import Frankl.CertificateCoefficientData.Rank{rank:02d}
import Frankl.CertificateCoarseBoxes
import CertificateLiterals
'''
        if rank>=2:s+=f'import Frankl.CertificateMembership.Rank{rank-2:02d}\n'
        s+=f'''\nset_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.Certificate.Rank{rank:02d}

nat_blobs "../CertificateRanks/MembershipRank{rank:02d}.bin" [
'''+',\n'.join(entries)+'\n]\n\n'+'\n'.join(proofs)
        s+='''
theorem certificates_membership (cell : Fin 173) {row : ℕ}
    (hr : row ∈ packedRecords 768 (certificates cell).rows (certificates cell).data) :
    ∃ i : Fin 26161, row = coarseRecord i := by
  fin_cases cell
'''
        s+=''.join(f'  · exact cell{cell:03d}Rows_catalogue hr\n' for cell in range(173))
        s+=f'\nend Frankl.Certificate.Rank{rank:02d}\n'
        (OUT/f'Rank{rank:02d}.lean').write_text(s)
    s='''import Frankl.CertificateCoefficientData
import Frankl.CertificateMembership.Rank23
import Frankl.CertificateMembership.Rank24

set_option maxRecDepth 100000
namespace Frankl.Certificate

theorem certificateCatalogue_membership (rank : Fin 25) (cell : Fin 173) {row : ℕ}
    (hr : row ∈ packedRecords 768 (certificateCatalogue rank cell).rows
      (certificateCatalogue rank cell).data) :
    ∃ i : Fin 26161, row = coarseRecord i := by
  fin_cases rank
'''
    s+=''.join(f'  · exact Rank{rank:02d}.certificates_membership cell hr\n' for rank in range(25))
    s+='\nend Frankl.Certificate\n'
    (ROOT/'Frankl/CertificateMembership.lean').write_text(s)
    print('Generated',count,'shared boxes and',sum(map(len,indices)),'membership checks')

if __name__=='__main__':main()
