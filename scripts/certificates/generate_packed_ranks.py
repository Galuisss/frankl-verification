"""Generate transparent literal inputs and Lean checks for every rank/moment cover."""
from pathlib import Path
import json,struct

ROOT=Path(__file__).resolve().parents[2]
DATA=ROOT/'certificates'
OUT=ROOT/'Frankl/CertificateRanks'
OUT.mkdir(exist_ok=True)

def signed(c):return 2*c if c>=0 else -2*c-1

def corner_weights(coefficients):
    """Pack the signs and reversed 128-bit coefficient lanes for the middle product digit."""
    mask32 = (1 << 32) - 1
    lower = sum(mask32 << (32*i) for i,c in enumerate(coefficients) if c >= 0)
    upper = ((1 << (32*len(coefficients))) - 1) ^ lower
    def reverse_lanes(entries):
        value = 0
        for entry in entries:
            value = (value << 128) | entry
        return value
    positive = reverse_lanes(max(c, 0) for c in coefficients)
    negative = reverse_lanes(max(-c, 0) for c in coefficients)
    return ', '.join(map(str, (lower, upper, positive, negative)))

def main():
    planes=json.loads((DATA/'planes.json').read_text())
    targets=dict(json.loads((DATA/'inputs.json').read_text())['ranks'])
    boxes=(DATA/'cover-boxes.bin').read_bytes()
    with (DATA/'cover-indices.bin').open('rb') as covers:
        for rank in range(25):
            blob=bytearray();names=[];proofs=[]
            for cell in range(173):
                plane=planes[rank*173+cell]
                assert plane['rank']==rank and plane['cell']==cell
                n=struct.unpack('<I',covers.read(4))[0]
                records=bytearray()
                for _ in range(n):
                    a,b,index=struct.unpack('<III',covers.read(12))
                    records+=boxes[88*index:88*(index+1)]
                    records+=struct.pack('<II',a,b)
                coeff=b''.join(struct.pack('<Q',signed(c)) for c in plane['coefficients'])
                blob+=coeff+records
                name=f'cell{cell:03d}'
                names.extend([f'  {name}Coeff : 88',f'  {name}Rows : {len(records)}'])
                params=', '.join(map(str,plane['multipliers']+[plane['u'],plane['v']]))
                proofs.append(f'''def {name}Parameters : ParameterIntegers := ⟨{params}⟩

theorem {name}Parameters_valid : {name}Parameters.Valid := by
  norm_num [ParameterIntegers.Valid, {name}Parameters]

private def {name}Weights : CornerWeights := ⟨{corner_weights(plane["coefficients"])}⟩

theorem {name}Accepted : PackedCoverAccepted {n} {name}Coeff {name}Rows ({targets[rank]*10**8}) :=
  fast_cover_sound {name}Weights (by decide +kernel) (by decide +kernel)
''')
            path=OUT/f'Rank{rank:02d}'
            path.with_suffix('.bin').write_bytes(blob)
            dependency='Frankl.CertificateFastCorner' if rank<2 else f'Frankl.CertificateRanks.Rank{rank-2:02d}'
            source=f'''import {dependency}
import CertificateLiterals

/-! Exact integer corner tests at rank `{rank}/24`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Frankl.Certificate.Rank{rank:02d}

nat_blobs "Rank{rank:02d}.bin" [
'''+',\n'.join(names)+'\n]\n\n'+'\n'.join(proofs)+f'\nend Frankl.Certificate.Rank{rank:02d}\n'
            path.with_suffix('.lean').write_text(source)
            print('Generated rank',rank,'bytes',len(blob),flush=True)
    (ROOT/'Frankl/CertificateRanks.lean').write_text('import Frankl.CertificateRanks.Rank23\nimport Frankl.CertificateRanks.Rank24\n')

if __name__=='__main__':main()
