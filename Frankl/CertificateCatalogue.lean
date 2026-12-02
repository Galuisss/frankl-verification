import Frankl.CertificateBaseline
import Frankl.CertificateMomentCells
import Frankl.CertificatePackedSound

namespace Frankl.Certificate

def rankIntegerBound (rank : Fin 25) : ℤ := rankEntries[rank.val]!*10^8
noncomputable def rankLower (rank : Fin 25) : ℝ := (rankEntries[rank.val]! : ℝ)/10^7

/-- The integer and coefficient certificates for one rank and moment cell. -/
structure CellCertificate (rank : Fin 25) (cell : Fin 173) where
  parameters : ParameterIntegers
  coeff : ℕ
  data : ℕ
  rows : ℕ
  parameters_valid : parameters.Valid
  accepted : PackedCoverAccepted rows coeff data (rankIntegerBound rank)
  coefficient_lower : ∀ {m Q : ℝ},
    coefficientMLower ≤ m ∧ m ≤ coefficientMUpper →
    coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper →
    ∀ i : Fin 11, (signedAt coeff i : ℝ)/10^8 ≤
      parameters.toPlane.coeff m (m-1636/10^6) Q (17/100) (273024/10^5)
        (3917801/10^6) ((rank.val : ℝ)/24) (momentEdge cell.val) (momentEdge (cell.val+1)) i

/-- The reusable numerical conclusion for a point of a certified continuous feature box. -/
theorem CellCertificate.dot_lower {rank : Fin 25} {cell : Fin 173}
    (cert : CellCertificate rank cell) {m Q : ℝ}
    (hm : coefficientMLower ≤ m ∧ m ≤ coefficientMUpper)
    (hQ : coefficientQLower ≤ Q ∧ Q ≤ coefficientQUpper)
    {index : ℕ} (hi : index < 153600) (z : Fin 11 → ℝ)
    (hfeatures : ∀ row ∈ packedRecords 768 cert.rows cert.data,
      recordFirst row ≤ index → index < recordEnd row →
      ∀ j : Fin 11, (unsignedAt row j : ℝ)/10^7 ≤ z j ∧
        z j ≤ (unsignedAt (row >>> 352) j : ℝ)/10^7) :
    rankLower rank ≤ ∑ i, cert.parameters.toPlane.coeff m (m-1636/10^6) Q
      (17/100) (273024/10^5) (3917801/10^6) ((rank.val : ℝ)/24)
      (momentEdge cell.val) (momentEdge (cell.val+1)) i*z i := by
  have h := packedCover_sound cert.accepted hi
    (cert.parameters.toPlane.coeff m (m-1636/10^6) Q (17/100) (273024/10^5)
      (3917801/10^6) ((rank.val : ℝ)/24) (momentEdge cell.val) (momentEdge (cell.val+1)))
    z (cert.coefficient_lower hm hQ) hfeatures
  have heq : rankLower rank = (rankIntegerBound rank : ℝ)/10^15 := by
    simp only [rankLower, rankIntegerBound, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  exact heq ▸ h

end Frankl.Certificate
