import Mathlib

/-! The scalar two-slice inequality underlying the downset generating bound. -/

noncomputable section

namespace Frankl

/-- The larger slice receives coefficient one and the smaller slice coefficient 2^d−1. -/
theorem downset_slice_inequality {a b u d : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hu : 0 ≤ u) (hd : 1 ≤ d) (hpow : (2 : ℝ) ^ d = 1 + u) :
    a ^ d + u * b ^ d ≤ (a + b) ^ d := by
  have ha : 0 ≤ a := hb.trans hba
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  by_cases hzero : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hdpos.ne']
  have hsum : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hzero)
  let lam := 2 * b / (a + b)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hsum.le
  have hlam1 : lam ≤ 1 := (div_le_one hsum).2 (by linarith)
  have hlamc : 0 ≤ 1 - lam := by linarith
  have hmeanA : (1 - lam) * (a + b) + lam * ((a + b) / 2) = a := by
    dsimp [lam]
    field_simp
    ring
  have hmeanB : (1 - lam) * (0 : ℝ) + lam * ((a + b) / 2) = b := by
    dsimp [lam]
    field_simp
    ring
  have hA := (convexOn_rpow hd).2 (show a + b ∈ Set.Ici (0 : ℝ) from hsum.le)
    (show (a + b) / 2 ∈ Set.Ici (0 : ℝ) by change 0 ≤ (a + b) / 2; positivity)
    hlamc hlam0 (by ring)
  have hB := (convexOn_rpow hd).2 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp)
    (show (a + b) / 2 ∈ Set.Ici (0 : ℝ) by change 0 ≤ (a + b) / 2; positivity)
    hlamc hlam0 (by ring)
  simp only [smul_eq_mul, hmeanA] at hA
  simp only [smul_eq_mul] at hB
  rw [hmeanB] at hB
  simp only [Real.zero_rpow hdpos.ne', mul_zero, zero_add] at hB
  have hhalf : (1 + u) * ((a + b) / 2) ^ d = (a + b) ^ d := by
    rw [Real.div_rpow hsum.le (by norm_num) d, hpow]
    have hden : 1 + u ≠ 0 := by linarith
    field_simp
  calc
    _ ≤ ((1 - lam) * (a + b) ^ d + lam * ((a + b) / 2) ^ d) +
        u * (lam * ((a + b) / 2) ^ d) := add_le_add hA (mul_le_mul_of_nonneg_left hB hu)
    _ = (1 - lam) * (a + b) ^ d + lam * ((1 + u) * ((a + b) / 2) ^ d) := by ring
    _ = (a + b) ^ d := by rw [hhalf]; ring

def downsetExponent (u : ℝ) : ℝ := Real.log (1 + u) / Real.log 2

theorem downsetExponent_ge_one {u : ℝ} (hu : 1 ≤ u) : 1 ≤ downsetExponent u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  apply (one_le_div hlog2).2
  exact Real.log_le_log (by norm_num) (by linarith)

theorem two_rpow_downsetExponent {u : ℝ} (hu : 1 ≤ u) : (2 : ℝ) ^ downsetExponent u = 1 + u := by
  simpa only [downsetExponent, Real.logb] using Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) (by linarith : 0 < 1 + u)

end Frankl
