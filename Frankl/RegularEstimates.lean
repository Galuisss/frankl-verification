import Frankl.RegularApproximation

/-! Scalar estimates for passing from exponentially small spread to exact regularity. -/

noncomputable section

namespace Frankl

/-- Compare the integer binary logarithm used in the correction with the real logarithm. -/
theorem nat_log_two_le_log (T : ℕ) (hT : 0 < T) :
    (Nat.log 2 T : ℝ) ≤ Real.log T / Real.log 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 T ≤ T := by
    exact_mod_cast Nat.pow_log_le_self 2 hT.ne'
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 T) hp
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hl

/-- A shifted polynomial times a geometric decay still tends to zero. -/
theorem tendsto_shifted_polynomial_geometric (q : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ q * r ^ k) Filter.atTop (nhds 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one q hr.le hr1).comp (Filter.tendsto_add_atTop_nat 1)
  have h' := h.mul_const r⁻¹
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, hr.ne'] using h'

/-- Polynomial size and logarithmic row count convert the correction budget to a single
    degree-17 polynomial times the prescribed error scale. -/
theorem correction_cost_le {T n : ℕ} (hT : 0 < T) {A D x t δ : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hx : 1 ≤ x) (ht : 0 ≤ t)
    (hn : (n : ℝ) ≤ A * x ^ 5) (hlog : Real.log T ≤ D * x ^ 4)
    (hδ : δ ≤ (1 + A) * x ^ 4 * t) :
    δ * (1 + 4 * (2 + (Nat.log 2 T : ℝ)) ^ 2 * n) ≤
      ((1 + A) * (1 + 4 * (2 + D / Real.log 2) ^ 2 * A)) * x ^ 17 * t := by
  let H := 2 + D / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hx13 : 1 ≤ x ^ 13 := one_le_pow₀ hx
  have hh : 2 + (Nat.log 2 T : ℝ) ≤ H * x ^ 4 := by
    have h := (nat_log_two_le_log T hT).trans (div_le_div_of_nonneg_right hlog hlog2.le)
    have heq : D * x ^ 4 / Real.log 2 = (D / Real.log 2) * x ^ 4 := by ring
    rw [heq] at h
    dsimp [H]
    nlinarith only [h, hx4]
  have hproduct : (2 + (Nat.log 2 T : ℝ)) ^ 2 * n ≤ H ^ 2 * A * x ^ 13 := by
    calc
      _ ≤ (H * x ^ 4) ^ 2 * (A * x ^ 5) := by gcongr
      _ = _ := by ring
  have hfactor : 1 + 4 * (2 + (Nat.log 2 T : ℝ)) ^ 2 * n ≤
      (1 + 4 * H ^ 2 * A) * x ^ 13 := by
    nlinarith only [hproduct, hx13]
  calc
    _ ≤ ((1 + A) * x ^ 4 * t) * (1 + 4 * (2 + (Nat.log 2 T : ℝ)) ^ 2 * n) :=
      mul_le_mul_of_nonneg_right hδ (by positivity)
    _ ≤ ((1 + A) * x ^ 4 * t) * ((1 + 4 * H ^ 2 * A) * x ^ 13) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by dsimp [H]; ring

/-- Dropping the logarithmic starting exponent only enlarges the geometric error. -/
theorem marker_precision_le_rate {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {r : ℝ}
    (hr : (N : ℝ)⁻¹ ≤ r) :
    (N : ℝ)⁻¹ ^ (Nat.log N k + k) ≤ r ^ k := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hN)
  have hi0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hi1 : (N : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hNp).mpr (by exact_mod_cast hN)
  have hipow : (N : ℝ)⁻¹ ^ Nat.log N k ≤ 1 := pow_le_one₀ hi0 hi1
  calc
    _ = (N : ℝ)⁻¹ ^ Nat.log N k * (N : ℝ)⁻¹ ^ k := pow_add _ _ _
    _ ≤ 1 * (N : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right hipow (pow_nonneg hi0 _)
    _ ≤ _ := by simp only [one_mul]; gcongr

end Frankl
