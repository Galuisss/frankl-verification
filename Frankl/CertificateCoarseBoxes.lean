import Frankl.CertificatePackedSound
import Frankl.CertificateRecordLiterals

/-! Shared coarse feature boxes, indexed once for the continuous enclosures. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Frankl.Certificate

nat_records coarseTable "CertificateRanks/CoarseBoxes.bin" 96

noncomputable def coarseRecordAt (i : ℕ) : ℕ := coarseTable.get i
noncomputable def coarseRecord (i : Fin 26161) : ℕ := coarseRecordAt i.val
noncomputable def coarseFirst (i : Fin 26161) : ℕ := recordFirst (coarseRecord i)
noncomputable def coarseEnd (i : Fin 26161) : ℕ := recordEnd (coarseRecord i)

/-- The manuscript's graded grid, including its final endpoint `fineBoundary 153600 = 1`. -/
def fineBoundary (i : ℕ) : ℚ :=
  let y : ℚ := ((i%768 : ℕ) : ℚ)/768
  (((i/768 : ℕ) : ℚ)+y*y*(3-2*y))/200

noncomputable def coarseLeft (i : Fin 26161) : ℚ := fineBoundary (coarseFirst i)
noncomputable def coarseRight (i : Fin 26161) : ℚ := fineBoundary (coarseEnd i)
noncomputable def coarseLower (i : Fin 26161) (j : Fin 11) : ℚ :=
  (unsignedAt (coarseRecord i) j : ℚ)/10^7
noncomputable def coarseUpper (i : Fin 26161) (j : Fin 11) : ℚ :=
  (unsignedAt (coarseRecord i >>> 352) j : ℚ)/10^7

theorem coarseLower_cast (i : Fin 26161) (j : Fin 11) :
    (coarseLower i j : ℝ) = (unsignedAt (coarseRecord i) j : ℝ)/10^7 := by
  norm_num [coarseLower]

theorem coarseUpper_cast (i : Fin 26161) (j : Fin 11) :
    (coarseUpper i j : ℝ) = (unsignedAt (coarseRecord i >>> 352) j : ℝ)/10^7 := by
  norm_num [coarseUpper]

/-- Every packed record in a plane names its unique shared coarse box. -/
def CatalogueMembership (n data indices : ℕ) : Prop :=
  List.Forall₂ (fun row i => i < 26161 ∧ row = coarseRecordAt i)
    (packedRecords 768 n data) (packedRecords 32 n indices)

noncomputable instance (n data indices : ℕ) : Decidable (CatalogueMembership n data indices) := by
  unfold CatalogueMembership
  exact inferInstance

private theorem forall2_catalogue_exists {rs ids : List ℕ} {row : ℕ}
    (h : List.Forall₂ (fun r i => i < 26161 ∧ r = coarseRecordAt i) rs ids)
    (hr : row ∈ rs) : ∃ i : Fin 26161, row = coarseRecord i := by
  induction h with
  | nil => simp at hr
  | @cons x i xs ids hrel htail ih =>
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨⟨i,hrel.1⟩,hrel.2⟩
      · exact ih hr

theorem CatalogueMembership.exists {n data indices row : ℕ}
    (h : CatalogueMembership n data indices) (hr : row ∈ packedRecords 768 n data) :
    ∃ i : Fin 26161, row = coarseRecord i :=
  forall2_catalogue_exists h hr

end Frankl.Certificate
