import Frankl.CertificateCoarseBoxes

namespace Frankl.Certificate

/-- Structural universal quantification over the shared balanced record table. -/
def AllRecords (P : ℕ → Prop) : Lean.RArray ℕ → Prop
  | .leaf row => P row
  | .branch _ l r => AllRecords P l ∧ AllRecords P r

noncomputable instance (P : ℕ → Prop) [DecidablePred P] (table : Lean.RArray ℕ) :
    Decidable (AllRecords P table) := by
  induction table with
  | leaf row => exact inferInstanceAs (Decidable (P row))
  | branch k l r ihl ihr => exact inferInstanceAs (Decidable (AllRecords P l ∧ AllRecords P r))

theorem AllRecords.get {P : ℕ → Prop} {table : Lean.RArray ℕ}
    (h : AllRecords P table) (i : ℕ) : P (table.get i) := by
  rw [Lean.RArray.get_eq_getImpl]
  induction table with
  | leaf row => exact h
  | branch k l r ihl ihr =>
      change AllRecords P l ∧ AllRecords P r at h
      simp only [Lean.RArray.getImpl]
      split_ifs
      · exact ihl h.1
      · exact ihr h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coarse_addresses_all :
    AllRecords (fun row => recordFirst row < recordEnd row ∧ recordEnd row ≤ 153600) coarseTable := by
  decide +kernel

theorem coarse_addresses (i : Fin 26161) : coarseFirst i < coarseEnd i ∧ coarseEnd i ≤ 153600 :=
  coarse_addresses_all.get i.val

end Frankl.Certificate
