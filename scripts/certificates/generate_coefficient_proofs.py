"""Generate exact rational corner proofs for the eleven coefficients of each plane."""
from pathlib import Path
from fractions import Fraction
import json

ROOT=Path(__file__).resolve().parents[2]
DATA=ROOT/'certificates'
OUT=ROOT/'Frankl/CertificateCoefficientData'
OUT.mkdir(exist_ok=True)

def rational(q):
    q=Fraction(q)
    return f'({q.numerator}/{q.denominator})'

def main():
    records=json.loads((DATA/'planes.json').read_text())
    import struct
    counts=[]
    with (DATA/'cover-indices.bin').open('rb') as stream:
        for _ in records:
            n=struct.unpack('<I',stream.read(4))[0];counts.append(n);stream.seek(12*n,1)
    edges=[Fraction(41,320)]
    for a,b,n in [(edges[0],Fraction(83,100),28),(Fraction(83,100),Fraction(997,1000),144),(Fraction(997,1000),Fraction(1),1)]:
        for j in range(1,n+1):edges.append(Fraction(round(((n-j)*a+j*b)/n*10**7),10**7))
    for rank in range(25):
        deps=f'import Frankl.CertificateRanks.Rank{rank:02d}\nimport Frankl.CertificateCatalogue\n'
        if rank>=2:deps+=f'import Frankl.CertificateCoefficientData.Rank{rank-2:02d}\n'
        s=deps+f'''\nset_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Frankl.Certificate.Rank{rank:02d}

'''
        for cell in range(173):
            row=records[rank*173+cell];name=f'cell{cell:03d}'
            vals=', '.join(map(str,row['coefficients']))
            s+=f'''def {name}CoefficientIntegers : Fin 11 → ℤ := ![{vals}]

theorem {name}Coefficient_decode (i : Fin 11) :
    signedAt {name}Coeff i = {name}CoefficientIntegers i := by
  fin_cases i <;> decide +kernel

theorem {name}Coefficient_bound {{m Q : ℝ}}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper) :
    ∀ i : Fin 11, (signedAt {name}Coeff i : ℝ)/10^8 ≤
      {name}Parameters.toPlane.coeff m (m-1636/10^6) Q (17/100)
        (273024/10^5) (3917801/10^6) ({rank}/24) ({int(edges[cell]*10**7)}/10^7) ({int(edges[cell+1]*10**7)}/10^7) i := by
  simp only [{name}Coefficient_decode]
  have h := coefficient_bound_of_integer_checks {name}Parameters {rank}
    {int(edges[cell]*10**7)} {int(edges[cell+1]*10**7)} {name}CoefficientIntegers hm hQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one] using h

noncomputable def {name}Certificate : CellCertificate ⟨{rank}, by decide⟩ ⟨{cell}, by decide⟩ where
  parameters := {name}Parameters
  coeff := {name}Coeff
  data := {name}Rows
  rows := {counts[rank*173+cell]}
  parameters_valid := {name}Parameters_valid
  accepted := by simpa [rankIntegerBound, rankEntries] using {name}Accepted
  coefficient_lower := by
    intro m Q hm hQ i
    simpa [momentEdge, momentEdges] using {name}Coefficient_bound hm hQ i


'''
        dispatch='(fun i : Fin 0 => Fin.elim0 i)'
        for cell in reversed(range(173)):
            dispatch=f'(Fin.cases cell{cell:03d}Certificate {dispatch})'
        s+=f'noncomputable def certificates : (cell : Fin 173) → CellCertificate ⟨{rank}, by decide⟩ cell :=\n  {dispatch}\n'
        s+=f'\nend Frankl.Certificate.Rank{rank:02d}\n'
        (OUT/f'Rank{rank:02d}.lean').write_text(s)
    dispatch='(fun i : Fin 0 => Fin.elim0 i)'
    for rank in reversed(range(25)):
        dispatch=f'(Fin.cases Rank{rank:02d}.certificates {dispatch})'
    (ROOT/'Frankl/CertificateCoefficientData.lean').write_text(
        'import Frankl.CertificateCoefficientData.Rank23\nimport Frankl.CertificateCoefficientData.Rank24\n\n'
        'set_option maxRecDepth 100000\nnamespace Frankl.Certificate\n'
        'noncomputable def certificateCatalogue : (rank : Fin 25) → (cell : Fin 173) → CellCertificate rank cell :=\n  '
        +dispatch+'\nend Frankl.Certificate\n')

if __name__=='__main__':main()
