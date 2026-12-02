import Frankl.RegularWeights

/-! Calibrate an individual marginal to a common target with a short marker schedule. -/

noncomputable section

namespace Frankl

def calibrationTarget (v b : ℝ) : ℝ := Real.log ((1 - v) / (1 - b))

theorem calibrationTarget_nonneg {v b : ℝ} (hvb : v ≤ b) (hb : b < 1) :
    0 ≤ calibrationTarget v b := by
  apply Real.log_nonneg
  apply (one_le_div (by linarith : 0 < 1 - b)).2
  linarith

theorem calibrationTarget_le {v b : ℝ} (hv : 0 ≤ v) (hvb : v ≤ b) (hb : b < 1) :
    calibrationTarget v b ≤ -Real.log (1 - b) := by
  have hbpos : 0 < 1 - b := by linarith
  have hvpos : 0 < 1 - v := by linarith
  have hratio : (1 - v) / (1 - b) ≤ 1 / (1 - b) :=
    div_le_div_of_nonneg_right (by linarith) hbpos.le
  have hlog := Real.log_le_log (div_pos hvpos hbpos) hratio
  simpa only [calibrationTarget, one_div, Real.log_inv] using hlog

theorem calibrationTarget_relation {v b : ℝ} (hvb : v ≤ b) (hb : b < 1) :
    (1 - v) * Real.exp (-calibrationTarget v b) = 1 - b := by
  have hbpos : 0 < 1 - b := by linarith
  have hvpos : 0 < 1 - v := by linarith
  rw [calibrationTarget, Real.exp_neg, Real.exp_log (div_pos hvpos hbpos), inv_div]
  field_simp

/-- A uniformly short list of rare markers raises v to within the finest marker scale
    below a prescribed b. -/
theorem exists_calibration_schedule {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {v b : ℝ} (hv : 0 ≤ v) (hvb : v ≤ b) (hb : b < 1) :
    ∃ a : ℕ → ℕ,
      let t := ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * markerWeight N (Nat.log N k + j)
      0 ≤ b - (1 - (1 - v) * Real.exp (-t)) ∧
      b - (1 - (1 - v) * Real.exp (-t)) ≤ (N : ℝ)⁻¹ ^ (Nat.log N k + k) ∧
      (∑ j ∈ Finset.range (k + 1), (a j : ℝ)) ≤ (2 * (-Real.log (1 - b)) + N) * k := by
  let L := calibrationTarget v b
  have hL : 0 ≤ L := calibrationTarget_nonneg hvb hb
  obtain ⟨a, hlow, hhigh, hcount⟩ := exists_linear_marker_schedule hN hk hL
  refine ⟨a, ?_⟩
  dsimp only
  have herror := or_frequency_error (hv.trans hvb) hb.le (calibrationTarget_relation hvb hb)
    hlow hhigh.le
  refine ⟨herror.1, ?_, ?_⟩
  · have hNp : 0 < N := lt_of_lt_of_le (by decide : 0 < 1) hN
    simpa only [exp_markerWeight_sub_one hNp] using herror.2
  · apply hcount.trans
    have hLupper := calibrationTarget_le hv hvb hb
    have hkreal : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right _ hkreal
    linarith

end Frankl
