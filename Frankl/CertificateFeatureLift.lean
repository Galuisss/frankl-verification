import Frankl.CertificateFeatureAtoms

namespace Frankl.CertificateFeature

/-- A checked interval of integer record indices. -/
def CoversIndices (P : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → P i

theorem coversIndices_join {P : ℕ → Prop} {lo mid hi : ℕ}
    (hleft : CoversIndices P lo mid) (hright : CoversIndices P mid hi) :
    CoversIndices P lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact hleft i hlo h
  · exact hright i (by omega) hhi

theorem coversIndices_of_fin {P : ℕ → Prop} (lo count : ℕ)
    (h : ∀ i : Fin count, P (lo+i.val)) : CoversIndices P lo (lo+count) := by
  intro i hlo hhi
  have hi : i-lo < count := by omega
  have H := h ⟨i-lo,hi⟩
  simpa only [Nat.add_sub_of_le hlo] using H

end Frankl.CertificateFeature
