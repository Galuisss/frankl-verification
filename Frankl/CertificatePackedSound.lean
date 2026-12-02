import Frankl.CertificatePacked
import Frankl.CertificateArithmetic

namespace Frankl.Certificate

def signedAt (data i : ℕ) : ℤ := readSigned 64 (data >>> (64*i))
def unsignedAt (data i : ℕ) : ℕ := (data >>> (32*i)) &&& 4294967295

theorem packedCornerSum_eq (n coeff lower upper : ℕ) :
    packedCornerSum n coeff lower upper =
      ∑ i : Fin n, if 0 ≤ signedAt coeff i then
        signedAt coeff i * (unsignedAt lower i : ℕ) else
        signedAt coeff i * (unsignedAt upper i : ℕ) := by
  induction n generalizing coeff lower upper with
  | zero => simp [packedCornerSum]
  | succ n ih =>
      rw [packedCornerSum, Fin.sum_univ_succ, ih]
      simp [signedAt, unsignedAt, ← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]

/-- The exact integer predicate checked in each packed rank has its intended real meaning. -/
theorem packedRow_sound {coeff row : ℕ} {bound : ℤ}
    (c z : Fin 11 → ℝ)
    (hc : ∀ i : Fin 11, (signedAt coeff i : ℝ)/10^8 ≤ c i)
    (hz : ∀ i : Fin 11, 0 ≤ z i)
    (hlo : ∀ i : Fin 11, (unsignedAt row i : ℝ)/10^7 ≤ z i)
    (hhi : ∀ i : Fin 11, z i ≤ (unsignedAt (row >>> 352) i : ℝ)/10^7)
    (hcheck : bound ≤ packedRowSum coeff row) :
    (bound : ℝ)/10^15 ≤ ∑ i, c i*z i := by
  apply integer_box_sound c z (fun i => signedAt coeff i)
    (fun i => (unsignedAt row i : ℤ)) (fun i => (unsignedAt (row >>> 352) i : ℤ))
    bound hc hz
  · intro i
    simpa only [Int.cast_natCast] using hlo i
  · intro i
    simpa only [Int.cast_natCast] using hhi i
  · simpa only [packedRowSum, packedCornerSum_eq] using hcheck

end Frankl.Certificate

namespace Frankl.Certificate

/-- A certified partition and its continuous feature enclosures bound the whole dot product. -/
theorem packedCover_sound {rows coeff data i : ℕ} {bound : ℤ}
    (hcheck : PackedCoverAccepted rows coeff data bound) (hi : i < 153600)
    (c z : Fin 11 → ℝ)
    (hc : ∀ j : Fin 11, (signedAt coeff j : ℝ)/10^8 ≤ c j)
    (hfeatures : ∀ row ∈ packedRecords 768 rows data,
      recordFirst row ≤ i → i < recordEnd row →
      ∀ j : Fin 11, (unsignedAt row j : ℝ)/10^7 ≤ z j ∧
        z j ≤ (unsignedAt (row >>> 352) j : ℝ)/10^7) :
    (bound : ℝ)/10^15 ≤ ∑ j, c j*z j := by
  obtain ⟨row, hrow, hfirst, hlast, hbound⟩ := packedCover_exists hcheck hi
  have hz := hfeatures row hrow hfirst hlast
  apply packedRow_sound c z hc _ (fun j => (hz j).1) (fun j => (hz j).2) hbound
  intro j
  exact (by positivity : (0 : ℝ) ≤ (unsignedAt row j : ℝ)/10^7).trans (hz j).1

end Frankl.Certificate
