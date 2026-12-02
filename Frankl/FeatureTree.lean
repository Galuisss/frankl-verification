import Frankl.FeatureTreeData
import Frankl.AtomReduction

namespace Frankl.CertificateFeature
open Certificate Numerics

private theorem select_piece {p left index : ℕ} {cs : List ℕ} (h : TreePieces p left cs)
    (hl : left ≤ index) (hr : index < recordEnd (coarseRecordAt p)) :
    ∃ c, treeStart c ≤ index ∧ index < treeEnd c ∧ TreeEdge p c := by
  induction cs generalizing left with
  | nil => change left=recordEnd _ at h; omega
  | cons c cs ih =>
    rcases h with ⟨hs,he,ht⟩
    by_cases hc : index  <  treeEnd c
    · exact ⟨c,hs ▸ hl,hc,he⟩
    · exact ih ht (by omega)

private theorem select_atom (h : ∀ i : Fin 26161, TreeLocal i.val) (p : Fin 26161) {i : ℕ}
    (hl : coarseFirst p ≤ i) (hr : i < coarseEnd p) :
    ∃ a : Fin featureAtomCount, atomFirst a ≤ i ∧ i < atomEnd a ∧
      HullContained (coarseRecord (atomOwner a)) (coarseRecord p) := by
  generalize hN : treeWidth p.val = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain ⟨c,hs,he,hc⟩ := select_piece (h p) hl hr
    by_cases ha : c%2=0
    · simp only [TreeEdge,ite_eq_left ha] at hc
      simp only [treeStart,treeEnd,ite_eq_left ha] at hs he
      let a : Fin featureAtomCount := ⟨c/2,hc.1⟩
      have heq : atomOwner a=p := Fin.ext hc.2
      exact ⟨a,hs,he,heq ▸ fun _ => ⟨le_rfl,le_rfl⟩⟩
    · simp only [TreeEdge,ite_eq_right ha] at hc
      simp only [treeStart,treeEnd,ite_eq_right ha] at hs he
      let k : Fin 26161 := ⟨c/2,hc.1⟩
      obtain ⟨a,ha₁,ha₂,H⟩ := ih (treeWidth (c/2)) (by simpa [hN] using hc.2.1) k hs he rfl
      exact ⟨a,ha₁,ha₂,fun j => ⟨(hc.2.2 j).1.trans (H j).1,(H j).2.trans (hc.2.2 j).2⟩⟩

/-- Each record inherits feature bounds along its immediate children. -/
theorem coarse_of_tree_replay (h : ∀ i : Fin 26161, TreeLocal i.val) (ha : AtomFeatureBounds) :
    CoarseFeatureBounds := by
  apply coarseFeatureBounds_of_atoms atomFirst atomEnd atomOwner _ _ ha
  · intro a
    obtain ⟨_,_,_,_,_,he⟩ := featureAtom_valid a
    change atomEndRaw _  ≤  (atomFirstRaw _ / 768+1)*768
    have hpos := (featureAtom_valid a).1
    omega
  · intro p i hl hr
    obtain ⟨a,hl,hr,H⟩ := select_atom h p hl hr
    refine ⟨a,hl,hr,fun j => ⟨?_,?_⟩⟩
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 10^7)
      exact_mod_cast (H j).1
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 10^7)
      exact_mod_cast (H j).2

end Frankl.CertificateFeature
