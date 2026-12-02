import Frankl.TwoBitLaw

/-! Algebraic decomposition of the two-bit trace gain and its logarithmic correction. -/

noncomputable section

namespace Frankl

open Real

def twoBitValue (b : Bool) : ℝ := if b then 1 else 0

def twoBitMarginalLog (p : ℝ) (b : Bool) : ℝ := if b then log p else log (1 - p)

theorem twoBitProduct_log {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (z : TwoBit) : log (twoBitProductCell p t z) =
      twoBitMarginalLog p z.1 + twoBitMarginalLog t z.2 := by
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> simp [twoBitProductCell, twoBitCell, twoBitMarginalLog]
  all_goals rw [Real.log_mul (by positivity) (by positivity)]

theorem twoBit_product_log_gain {p t : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < t) (ht1 : t < 1) (δ : ℝ) :
    (∑ z : TwoBit, (twoBitCell p t δ z - twoBitUnionCell p t δ z) * log (twoBitProductCell p t z)) =
      dOne p + dOne t := by
  simp_rw [twoBitProduct_log hp hp1 ht ht1]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, twoBitCell, twoBitUnionCell, twoBitMarginalLog, dOne]
  ring

theorem twoBitGain_decompose {p t : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < t) (ht1 : t < 1) (δ : ℝ) :
    twoBitGain p t δ = dOne p + dOne t + twoBitKL p t δ -
      ∑ z : TwoBit, twoBitUnionCell p t δ z * twoBitLogRatio p t δ z := by
  rw [← twoBit_product_log_gain hp hp1 ht ht1 δ]
  unfold twoBitGain twoBitKL twoBitLogRatio
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- Centering each Bernoulli bit exhibits the unique covariance direction. -/
theorem twoBit_ratio_identity {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (δ : ℝ) (z : TwoBit) :
    twoBitCell p t δ z / twoBitProductCell p t z - 1 =
      (δ / twoBitK p t) * (twoBitValue z.1 - p) * (twoBitValue z.2 - t) := by
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> dsimp [twoBitCell, twoBitProductCell, twoBitK, twoBitValue]
  all_goals
    field_simp [hp.ne', (sub_pos.mpr hp1).ne', ht.ne', (sub_pos.mpr ht1).ne']
    ring

/-- The centered second moment under the independent-union law. -/
theorem twoBitUnion_centered_moment (p t δ : ℝ) :
    (∑ z : TwoBit, twoBitUnionCell p t δ z * (twoBitValue z.1 - p) * (twoBitValue z.2 - t)) =
      twoBitK p t + 2 * (1 - p) * (1 - t) * δ + δ ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, twoBitUnionCell, twoBitValue]
  unfold twoBitK
  ring

theorem twoBitUnion_ratio_sum {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (δ : ℝ) :
    (∑ z : TwoBit, twoBitUnionCell p t δ z * (twoBitCell p t δ z / twoBitProductCell p t z - 1)) =
      δ + 2 * δ ^ 2 / (p * t) + δ ^ 3 / twoBitK p t := by
  calc
    _ = (δ / twoBitK p t) * ∑ z : TwoBit,
        twoBitUnionCell p t δ z * (twoBitValue z.1 - p) * (twoBitValue z.2 - t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [twoBit_ratio_identity hp hp1 ht ht1]
      ring
    _ = _ := by
      rw [twoBitUnion_centered_moment]
      unfold twoBitK
      field_simp [hp.ne', (sub_pos.mpr hp1).ne', ht.ne', (sub_pos.mpr ht1).ne']

theorem twoBitUnion_logRatio_le {p t δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (hP : ∀ z, 0 < twoBitCell p t δ z) :
    (∑ z : TwoBit, twoBitUnionCell p t δ z * twoBitLogRatio p t δ z) ≤
      δ + 2 * δ ^ 2 / (p * t) + δ ^ 3 / twoBitK p t := by
  rw [← twoBitUnion_ratio_sum hp hp1 ht ht1 δ]
  apply Finset.sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (twoBitUnion_nonneg p t δ (fun z => (hP z).le) z)
  have hQ := twoBitProduct_pos hp hp1 ht ht1 z
  have h := Real.log_le_sub_one_of_pos (div_pos (hP z) hQ)
  rwa [Real.log_div (hP z).ne' hQ.ne'] at h

end Frankl
