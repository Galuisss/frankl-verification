import Frankl.PartitionDownset
import Frankl.PartitionMass
import Frankl.PartitionHolder

/-! The sharp generating-function bound for finite union-closed families. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

@[simp] theorem generatingSum_powerset (U : Finset α) (t : ℝ) :
    generatingSum U.powerset t = (1 + t) ^ U.card := by
  simpa [generatingSum, add_comm] using Finset.sum_pow_mul_eq_add_pow t (1 : ℝ) U

/-- The generating-function inequality for an interior parameter. -/
theorem UnionClosed.generatingSum_le_interior {F : Family α} (hF : UnionClosed F) (hn : F.Nonempty)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    generatingSum F t ≤ (1 + t) ^ (Real.log F.card / Real.log 2) := by
  let U := support F
  let H := reimerImage F
  let D := complementRows U H
  have hOn : ∀ C ∈ H, C ⊆ U := reimerImage_on F
  have hD : DownwardClosed D := (reimerImage_upwardOn F).complementRows hOn
  have hDOn : ∀ C ∈ D, C ⊆ U := by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.sdiff_subset
  have hDcard : D.card = F.card := by
    rw [complementRows_card hOn, reimerImage_card]
  have hsumD : generatingSum D t⁻¹ =
      ∑ C ∈ F, t⁻¹ ^ (U \ reimerMap F C).card := by
    unfold generatingSum
    dsimp only [D, H, complementRows]
    rw [Finset.sum_image (complement_injOn hOn)]
    change (∑ C ∈ reimerImage F, t⁻¹ ^ (U \ C).card) = _
    rw [reimerImage_eq_image, Finset.sum_image (reimerMap_injOn F)]
  have hu : 1 ≤ 1 / t := (one_le_div ht).2 ht1.le
  have hdown := downset_generating_bound U hDOn hD (1 / t) hu
  have hgSum : (∑ C ∈ F, t⁻¹ ^ (U \ reimerMap F C).card) ≤
      (F.card : ℝ) ^ downsetExponent (1 / t) := by
    simpa only [one_div, hsumD, hDcard] using hdown
  let s := partitionS t
  let a := partitionAlpha t
  let m := fun C : Finset α => s ^ C.card * (1 - s) ^ (U \ reimerMap F C).card
  let g := fun C : Finset α => t⁻¹ ^ (U \ reimerMap F C).card
  have hs : 0 < s := partitionS_pos ht
  have hs1 : s < 1 := (partitionS_lt ht).trans ht1
  have ha := partitionAlpha_mem ht ht1
  have hm : ∀ C ∈ F, 0 ≤ m C := fun C _ => mul_nonneg (pow_nonneg hs.le _) (pow_nonneg (by linarith) _)
  have hg : ∀ C ∈ F, 0 ≤ g C := fun C _ => pow_nonneg (by positivity) _
  have hmSum : (∑ C ∈ F, m C) ≤ 1 := hF.reimer_interval_mass_le_one hs.le hs1.le
  have hfactor : generatingSum F t = ∑ C ∈ F, (m C) ^ a * (g C) ^ (1 - a) := by
    apply Finset.sum_congr rfl
    intro C hC
    exact partition_holder_factorization ht ht1 C.card (U \ reimerMap F C).card
  have hholder := finite_weighted_holder F m g hm hg ha.1 ha.2
  have hmass : (∑ C ∈ F, m C) ^ a ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (Finset.sum_nonneg hm) hmSum ha.1.le
  have hgpow : (∑ C ∈ F, g C) ^ (1 - a) ≤
      ((F.card : ℝ) ^ downsetExponent (1 / t)) ^ (1 - a) :=
    Real.rpow_le_rpow (Finset.sum_nonneg hg) hgSum (by linarith)
  have hNpos : (0 : ℝ) < F.card := by exact_mod_cast hn.card_pos
  rw [hfactor]
  calc
    _ ≤ _ := hholder
    _ ≤ 1 * (((F.card : ℝ) ^ downsetExponent (1 / t)) ^ (1 - a)) :=
      mul_le_mul hmass hgpow (Real.rpow_nonneg (Finset.sum_nonneg hg) _) (by norm_num)
    _ = (F.card : ℝ) ^ downsetExponent t := by
      rw [one_mul, ← Real.rpow_mul hNpos.le]
      congr 1
      rw [mul_comm]
      exact partition_exponent_identity ht ht1
    _ = _ := by
      rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos (by linarith : 0 < 1 + t)]
      congr 1
      unfold downsetExponent
      ring

/-- Sharp generating-function bound for all parameters in the closed unit interval. -/
theorem UnionClosed.generatingSum_le {F : Family α} (hF : UnionClosed F) (hn : F.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    generatingSum F t ≤ (1 + t) ^ (Real.log F.card / Real.log 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · have hsub : F ⊆ (support F).powerset := by
      intro C hC
      exact Finset.mem_powerset.mpr (fun i hi => mem_support.mpr ⟨C, hC, hi⟩)
    have hsum : generatingSum F 0 ≤ generatingSum (support F).powerset 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun C _ _ => pow_nonneg (by norm_num) _)
    simpa only [generatingSum_powerset, add_zero, one_pow, Real.one_rpow] using hsum
  · rcases lt_or_eq_of_le ht1 with ht1 | rfl
    · exact hF.generatingSum_le_interior hn ht ht1
    · have hNpos : (0 : ℝ) < F.card := by exact_mod_cast hn.card_pos
      have heq : (2 : ℝ) ^ (Real.log F.card / Real.log 2) = F.card := by
        simpa only [Real.logb] using Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1) hNpos
      have h12 : (1 : ℝ) + 1 = 2 := by norm_num
      simpa [generatingSum, h12] using heq.ge

/-- Every power set attains equality. -/
theorem generatingSum_powerset_eq_bound (U : Finset α) (t : ℝ) :
    generatingSum U.powerset t = (1 + t) ^ (Real.log U.powerset.card / Real.log 2) := by
  rw [generatingSum_powerset, Finset.card_powerset]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [mul_div_cancel_right₀ _ hlog2, Real.rpow_natCast]

end Frankl
