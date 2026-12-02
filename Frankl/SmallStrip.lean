import Frankl.SlopeBounds
import Frankl.MomentEnvelope
import Frankl.BaselineDiagonal
import Frankl.CalibratedBoxes

namespace Frankl
open Set Real
noncomputable section

theorem joint_le_right {f : ℝ → ℝ} (hf : AdmissibleResponse f) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ≤ jointInput f x y ∧ jointInput f x y ≤ y := by
  obtain ⟨hx₀,hx₁⟩ := hf _ hx
  obtain ⟨hy₀,hy₁⟩ := hf _ hy
  have H := mul_le_mul (hx₁.trans (min_le_right ..)) (hy₁.trans (min_le_left ..)) hy₀
    (sub_nonneg.mpr hx.2)
  unfold jointInput
  constructor <;> nlinarith [mul_nonneg hx₀ hy₀]

theorem entropy_diagonal_small {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    binEntropy (diagonalInput y) ≤ (3/2)*y^2*(1-2*log y) := by
  have hI := diagonalInput_interior hy
  have hs := (binEntropy_nonneg hI.1.le hI.2.le)
  have hX : y^2 ≤ diagonalInput y := by unfold diagonalInput; nlinarith [sq_nonneg (baseResponse y)]
  have hU : diagonalInput y ≤ (3/2)*y^2 := by
    rw [diagonalInput_eq]
    have h1 : (1-y)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (sub_nonneg.mpr hy.2.le) (show 1-y ≤ 1 by linarith [hy.1]) 2
    have H := mul_le_mul tau_bounds.2.le h1 (sq_nonneg _) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left H (sq_nonneg y)]
  have hlog := log_le_log (sq_pos_of_pos hy.1) hX
  rw [log_pow] at hlog
  have hH := (entropy_log_bounds (Ioo_subset_Icc_self hI)).2
  have hr : 0 ≤ 1-log (diagonalInput y) := by linarith [log_nonpos hI.1.le hI.2.le]
  have ht : 1-log (diagonalInput y) ≤ 1-2*log y := by push_cast at hlog; linarith
  exact hH.trans (mul_le_mul hU ht hr (by positivity))

theorem phi_small_sq {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    (log 2*phi y)^2 ≤ (105/100)*y^2*(1-2*log y) := by
  have H := entropy_diagonal_small hy
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  have hmax : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
  have e0 := (diagonalInput_interior hy)
  have he := binEntropy_nonneg e0.1.le e0.2.le
  have H' := mul_le_mul H hmax hlog.le (he.trans H)
  have hi := phi_sq_eq (Ioo_subset_Icc_self hy)
  nlinarith only [H',congrArg (fun v : ℝ => v*log 2) hi]

theorem calibrated_small {x y : ℝ} (hx : x ∈ Icc (0.4:ℝ) 0.67)
    (hy : y ∈ Icc (0:ℝ) (1/1024)) : Numerics.CalibratedAt x y := by
  have hxU : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyU : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have hyf : calibratedResponse y = baseResponse y := by
    unfold calibratedResponse
    rw [if_neg (show ¬ (2/5 ≤ y ∧ y ≤ 1/2) by rintro ⟨h,_⟩; linarith [hy.2]),
      if_neg (show ¬ (1/2 < y ∧ y ≤ 67/100) by rintro ⟨h,_⟩; linarith [hy.2])]
  have hyA : improvement y = 0 := by
    simp [improvement,jointInput,hyf,phi,diagonalInput,sq]
  unfold Numerics.CalibratedAt
  rw [hyA,mul_zero,add_zero]
  rcases hy.1.eq_or_lt with he|hy0
  · subst y
    simp [jointInput,hyf,baseResponse,phi_zero]
  have hx0 : 0 < x := by linarith [hx.1]
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy0,by linarith [hy.2]⟩
  let z := -log y
  have hz : 6.9 ≤ z := by
    have h := log_le_log hy0 hy.2
    rw [show (1/1024:ℝ)=(2:ℝ)^(-10:ℤ) by norm_num,log_zpow] at h
    dsimp [z]; push_cast at h; linarith [log_two_gt_d9]
  have hlogy : -0.01 ≤ log (1-y) := by
    have h := one_sub_inv_le_log_of_pos (sub_pos.mpr hy'.2)
    have hpos : 0 < 1-y := sub_pos.mpr hy'.2
    have hl : (1-y)⁻¹ ≤ 1.01 := by
      rw [← one_div, div_le_iff₀ hpos]
      linarith [hy.2]
    linarith
  have Hgain := (calibration_band hx).1
  let J := jointInput calibratedResponse x y
  let I := jointInput baseResponse x y
  have hf₀ := (base_admissible _ hyU).1
  have hdiff : J-I=(calibratedResponse x-baseResponse x)*baseResponse y := by
    dsimp [I,J,jointInput]; rw [hyf]; ring
  have hIJ : I ≤ J := by nlinarith [mul_nonneg (sub_nonneg.mpr Hgain) hf₀]
  have hJ := joint_le_right calibrated_admissible hxU hyU
  have hI := joint_le_right base_admissible hxU hyU
  have hI0 : 0 < I := (mul_pos hx0 hy0).trans_le hI.1
  have hJ0 := hI0.trans_le hIJ
  have hJu : J ≤ y := hJ.2
  have hJlt := hJu.trans_lt hy'.2
  have hderiv : z-0.01 ≤ logSlope J := by
    have h := logSlope_antitone ⟨hJ0,hJlt⟩ hy' hJu
    unfold logSlope at *; dsimp [z]; linarith
  have hfY : 0.69*y ≤ baseResponse y := by
    have hτ : 0.7 ≤ sqrt tau := (le_sqrt (by norm_num) tau_bounds.1.le).mpr (by linarith [tau_precise.1])
    have h := mul_le_mul hτ (show 0.999 ≤ 1-y by linarith [hy.2])
      (by norm_num : (0:ℝ)≤0.999) (sqrt_nonneg _)
    unfold baseResponse
    nlinarith [mul_le_mul_of_nonneg_right h hy0.le]
  have hnum : (0.9*log 2*phi y)^2 ≤ (0.69*y*(z-0.01))^2 := by
    have h := phi_small_sq hy'
    rw [show 1-2*log y=1+2*z by dsimp [z]; ring] at h
    have hpoly : (0.9:ℝ)^2*(105/100)*(1+2*z) ≤ 0.69^2*(z-0.01)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ z-6.9 by linarith) (show 0 ≤ z by linarith)]
    nlinarith only [h,mul_le_mul_of_nonneg_right hpoly (sq_nonneg y)]
  have hminor := le_of_sq_le_sq hnum (mul_nonneg (by positivity) (by linarith))
  have hfder := mul_le_mul hfY hderiv (show 0 ≤ z-0.01 by linarith) hf₀
  have hcost := (entropy_increment hI0 hJlt hIJ).1
  have hA := improvement_le_response_change hx
  have hbase := baseline_product hxU hyU
  have h0 := (phi_unit hyU).1
  have hg := log_pos (by norm_num : (1:ℝ)<2)
  have hchange := mul_le_mul_of_nonneg_left (hminor.trans hfder) (sub_nonneg.mpr Hgain)
  have hgain := mul_le_mul_of_nonneg_right hA (mul_nonneg hg.le h0)
  change log 2*phi x*phi y ≤ binEntropy I at hbase
  change _ ≤ binEntropy J
  nlinarith only [hbase,hgain,hchange,hcost,congrArg (fun s : ℝ => s*logSlope J) hdiff]

end
end Frankl
