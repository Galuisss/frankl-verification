import Frankl.RegularCalibration
import Frankl.RegularMaskSlots

/-! Choose and pad the individual calibration schedules to a common marker-slot count. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

theorem exists_calibrated_masks {F : Family α} (hF : HasNonempty F) {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) (b : ℝ) (hb : b < 1)
    (hupper : ∀ i ∈ support F, frequency F i ≤ b)
    (markers : Fin (k + 1) → α)
    (hmarkers : ∀ j, 1 - frequency F (markers j) =
      Real.exp (-markerWeight N (Nat.log N k + j.val))) :
    ∃ d : ℕ, ∃ masks : (support F) → Fin d → Option α,
      (d : ℝ) ≤ (2 * (-Real.log (1 - b)) + N) * k ∧
      ∀ i : support F,
        1 - readingAbsenceProbability F (masks i) ≤ b ∧
        0 ≤ b - (1 - (1 - frequency F i.val) * readingAbsenceProbability F (masks i)) ∧
        b - (1 - (1 - frequency F i.val) * readingAbsenceProbability F (masks i)) ≤
          (N : ℝ)⁻¹ ^ (Nat.log N k + k) := by
  classical
  have hex := fun i : support F => exists_calibration_schedule hN hk (frequency_nonneg F i.val)
    (hupper i.val i.2) hb
  choose a ha using hex
  let af : (support F) → Fin (k + 1) → ℕ := fun i j => a i j.val
  let d := Finset.univ.sup (fun i : support F => Fintype.card (MarkerSlots (af i)))
  have hd : ∀ i, Fintype.card (MarkerSlots (af i)) ≤ d :=
    fun i => Finset.le_sup (f := fun i : support F => Fintype.card (MarkerSlots (af i))) (Finset.mem_univ i)
  let masks : (support F) → Fin d → Option α := fun i => scheduleMask (af i) markers (hd i)
  have hcard : ∀ i : support F, (Fintype.card (MarkerSlots (af i)) : ℝ) =
      ∑ j ∈ Finset.range (k + 1), (a i j : ℝ) := by
    intro i
    rw [markerSlots_card, Nat.cast_sum]
    exact Fin.sum_univ_eq_sum_range (fun j => (a i j : ℝ)) _
  refine ⟨d, masks, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hasNonempty_iff.mp hF
    have hI : (Finset.univ : Finset (support F)).Nonempty := ⟨⟨i, hi⟩, Finset.mem_univ _⟩
    obtain ⟨imax, himax, heq⟩ := Finset.exists_mem_eq_sup Finset.univ hI
      (fun i : support F => Fintype.card (MarkerSlots (af i)))
    have hdeq : d = Fintype.card (MarkerSlots (af imax)) := heq
    rw [hdeq, hcard]
    exact (ha imax).2.2
  · intro i
    have habs := scheduleMask_absence_exp F (af i) markers (hd i)
      (fun j => markerWeight N (Nat.log N k + j.val)) hmarkers
    have hsum : (∑ j : Fin (k + 1), (af i j : ℝ) * markerWeight N (Nat.log N k + j.val)) =
        ∑ j ∈ Finset.range (k + 1), (a i j : ℝ) * markerWeight N (Nat.log N k + j) :=
      Fin.sum_univ_eq_sum_range (fun j => (a i j : ℝ) * markerWeight N (Nat.log N k + j)) _
    rw [hsum] at habs
    have hlow := (ha i).1
    have hhigh := (ha i).2.1
    change 1 - readingAbsenceProbability F (scheduleMask (af i) markers (hd i)) ≤ b ∧ _
    rw [habs]
    refine ⟨?_, hlow, hhigh⟩
    have hprod := mul_nonneg (frequency_nonneg F i.val)
      (Real.exp_nonneg (-∑ j ∈ Finset.range (k + 1), (a i j : ℝ) * markerWeight N (Nat.log N k + j)))
    nlinarith

end Frankl
