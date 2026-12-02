import Mathlib.Analysis.Complex.ExponentialBounds
import Frankl.Responses

namespace Frankl
open Real Set
noncomputable section

def gainWeight := 2*baselineMean-1
def residualNumerator (x : ℝ) := gainWeight*binEntropy (diagonalInput x)-deficit x x

theorem gainWeight_pos : (23/100:ℝ) ≤ gainWeight := by
  unfold gainWeight; linarith [baseline_constant_bounds.1]

private theorem entropy_neg_mul_log {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    -x*log x ≤ binEntropy x := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact le_add_of_nonneg_right (negMulLog_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1]))

theorem deficit_diag_le_end {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    deficit x x ≤ 2*(1-x)*log 2 := by
  rcases hx.2.eq_or_lt with h|h
  · simp [h,deficit]
  rw [deficit_diag hx]
  have h₁ : log (1+x) ≤ log 2 := log_le_log (by linarith [hx.1]) (by linarith [hx.2])
  have h₂ := log_nonpos (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  have h₃ : (1+x)*log (1+x) ≤ 2*log 2 := mul_le_mul (by linarith [hx.2])
    h₁ (log_nonneg (by linarith [hx.1])) (by norm_num)
  have H : (1+x)*log (1+x)+(1-x)*log (1-x) ≤ 2*log 2 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) h₂]
  nlinarith [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hx.2)]

theorem small_diagonal_entropy {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/65536)) :
    (32*log 2)*x^2 ≤ binEntropy (diagonalInput x) := by
  rcases hx.1.eq_or_lt with h|h
  · simp [←h,diagonalInput,baseResponse]
  have hsmall := hx.2
  have hpos := tau_bounds.1
  have hU := diagonalInput_eq x
  have hX := pow_le_pow_left₀ h.le hsmall 2
  have hxx : x^2 ≤ diagonalInput x := by dsimp [diagonalInput]; nlinarith [sq_nonneg (baseResponse x)]
  have h0 : x ∈ Icc (0:ℝ) 1 := ⟨h.le,by linarith⟩
  have hr := baseResponse_admissible h0
  have hu : diagonalInput x ≤ 2⁻¹ := by
    dsimp [diagonalInput]; nlinarith [pow_le_pow_left₀ hr.1 hr.2.1 2]
  have H := binEntropy_strictMonoOn.monotoneOn
    (show x^2 ∈ Icc (0:ℝ) 2⁻¹ from ⟨sq_nonneg _,hxx.trans hu⟩)
    (show diagonalInput x ∈ Icc (0:ℝ) 2⁻¹ from ⟨(diagonalInput_unit h0).1,hu⟩) hxx
  have hlog := log_le_log (sq_pos_of_pos h) hX
  rw [show ((1/65536:ℝ)^2)=(2:ℝ)^(-32:ℤ) by norm_num, log_zpow] at hlog
  have hE := entropy_neg_mul_log (show x^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg _,by linarith⟩)
  push_cast at hlog
  nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg x)]

theorem large_diagonal_entropy {x : ℝ} (hx : x ∈ Icc (1-1/65536:ℝ) 1) :
    (27*log 2)*(1-x) ≤ binEntropy (diagonalInput x) := by
  rcases hx.2.eq_or_lt with h|h
  · simp [h,diagonalInput,baseResponse]
  have hnear := hx.1
  have hx0 : x ∈ Icc (0:ℝ) 1 := ⟨by linarith,h.le⟩
  have hform : 1-diagonalInput x = (1-x)*(1+x-tau*x^2*(1-x)) := by rw [diagonalInput_eq]; ring
  have hx2 := pow_le_pow_left₀ hx0.1 h.le 2
  have hT : 0 ≤ tau*x^2*(1-x) := mul_nonneg (mul_nonneg tau_bounds.1.le (sq_nonneg x)) (sub_nonneg.mpr h.le)
  have hT' : tau*x^2*(1-x) ≤ 1/65536 := by
    have H : tau*x^2 ≤ 1 := (mul_le_of_le_one_right tau_bounds.1.le
      (by simpa using hx2)).trans (by linarith [tau_bounds.2])
    calc tau*x^2*(1-x) ≤ 1*(1/65536) := mul_le_mul H (by linarith) (sub_nonneg.mpr h.le) zero_le_one
         _ = _ := one_mul _
  have hL : (9/5)*(1-x) ≤ 1-diagonalInput x := by
    rw [hform,mul_comm (9/5)]
    apply mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr h.le)
  have hU : 1-diagonalInput x ≤ 2*(1-x) := by
    rw [hform,mul_comm (2:ℝ)]; apply mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr h.le)
  have hv : 0 < 1-diagonalInput x := by linarith
  have hlog := log_le_log hv (show 1-diagonalInput x ≤ (2:ℝ)^(-15:ℤ) by norm_num; linarith)
  rw [log_zpow] at hlog
  push_cast at hlog
  have hu := diagonalInput_unit hx0
  have hE := entropy_neg_mul_log (show (1-diagonalInput x) ∈ Icc (0:ℝ) 1 from
    ⟨hv.le,by linarith [hu.1]⟩)
  rw [binEntropy_one_sub] at hE
  nlinarith [mul_le_mul_of_nonneg_left hlog hv.le, mul_le_mul_of_nonneg_right hL (log_pos (by norm_num : (1:ℝ)<2)).le]

/-- On the two logarithmic endpoint strips the last summand alone pays the
clipped-tail cost, and hence also the baseline deficit. -/
theorem end_tail_budget {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hend : x ≤ 1/65536 ∨ 1-1/65536 ≤ x) :
    (13/2)*deficit x x ≤ (3/4)*(37/10)*gainWeight*binEntropy (diagonalInput x) := by
  have hI := diagonalInput_unit hx
  have hq := mul_le_mul_of_nonneg_right gainWeight_pos (binEntropy_nonneg hI.1 hI.2)
  have hlog : (69/100:ℝ) ≤ log 2 := by
    linarith [Real.log_two_gt_d9]
  rcases hend with h|h
  · have hD := deficit_le_product hx hx
    have hE := small_diagonal_entropy ⟨hx.1,h⟩
    nlinarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg x)]
  · have hD := deficit_diag_le_end hx
    have hE := large_diagonal_entropy ⟨h,hx.2⟩
    nlinarith [mul_nonneg (log_pos (by norm_num : (1:ℝ)<2)).le (sub_nonneg.mpr hx.2)]

end
end Frankl
