import Frankl.ContactConstants
import Frankl.EntropyCoupling

/-! The one-bit gain, its monotonicity, and the numerical margins in the two-bit argument. -/

noncomputable section

namespace Frankl

open Real Set

def dOne (x : ℝ) : ℝ := x * (1 - x) * (log (1 - x) - log x)

def dOneSlope (x : ℝ) : ℝ := (1 - 2 * x) * (log (1 - x) - log x) - 1

theorem dOne_eq_ratio {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    dOne x = x * (1 - x) * log ((1 - x) / x) := by
  rw [Real.log_div (sub_pos.mpr hx1).ne' hx.ne']
  rfl

theorem dOne_hasDeriv {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : HasDerivAt dOne (dOneSlope x) x := by
  have h1 : 0 < 1 - x := by linarith
  have hlog := (((hasDerivAt_id x).const_sub 1).log h1.ne').sub (Real.hasDerivAt_log hx.ne')
  have hprod := (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
  have h := hprod.mul hlog
  convert h using 1
  · rfl
  · simp only [id_eq, Pi.mul_apply, Pi.sub_apply]
    unfold dOneSlope
    field_simp
    ring

theorem dOneSlope_neg {x : ℝ} (hx : x ∈ Icc (1/5 : ℝ) (2/5)) : dOneSlope x < 0 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : x < 1 := by linarith [hx.2]
  have hratio : (1 - x) / x ≤ 4 := (div_le_iff₀ hx0).2 (by linarith [hx.1])
  have hlog := Real.log_le_log (div_pos (sub_pos.mpr hx1) hx0) hratio
  have hlog4 : log (4 : ℝ) < 7/5 := by
    have hlog2 := Certificate.log_two_upper
    have heq : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [heq]
    norm_num at hlog2
    linarith
  rw [Real.log_div (sub_pos.mpr hx1).ne' hx0.ne'] at hlog
  have hcoeff : 0 ≤ 1 - 2 * x := by linarith [hx.2]
  have hprod := mul_le_mul_of_nonneg_left (hlog.trans hlog4.le) hcoeff
  unfold dOneSlope
  nlinarith only [hprod, hx.1]

theorem dOne_antitone : AntitoneOn dOne (Icc (1/5 : ℝ) (2/5)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (fun x hx => (dOne_hasDeriv (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
    (fun x hx => (dOne_hasDeriv (by have h := interior_subset hx; linarith [h.1])
      (by have h := interior_subset hx; linarith [h.2])).hasDerivWithinAt)
  intro x hx
  exact (dOneSlope_neg (interior_subset hx)).le

theorem twoBit_log_two_lower : (69/100 : ℝ) ≤ log 2 := by
  have h := Certificate.le_log_of_approx (x := 2) (l := 69/100) (e := 0)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h
  exact h

theorem twoBit_log_ratio_upper : log (31/19 : ℝ) ≤ 1/2 := by
  have h := Certificate.log_le_of_approx (x := 31/19) (u := 1/2) (e := 0)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h
  exact h

theorem dOne_gap : (1/32 : ℝ) < dOne (1/3) - dOne (19/50) := by
  have h1 : dOne (1/3) = (2/9 : ℝ) * log 2 := by
    rw [dOne_eq_ratio (by norm_num) (by norm_num)]
    norm_num
  have h2 : dOne (19/50) = (589/2500 : ℝ) * log (31/19 : ℝ) := by
    rw [dOne_eq_ratio (by norm_num) (by norm_num)]
    norm_num
  rw [h1, h2]
  nlinarith only [twoBit_log_two_lower, twoBit_log_ratio_upper]

theorem twoBit_constant_bounds : (19/50 : ℝ) < cStar ∧ cStar < 2/5 ∧
    0 < baselineMean ∧ baselineMean < 5/8 := by
  have hL := baseline_constant_bounds.1
  have hU := baseline_constant_bounds.2.1
  unfold baselineMean at *
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem two_mul_log_two_le_binEntropy {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1/2) :
    2 * p * log 2 ≤ binEntropy p := by
  have h := strictConcave_binEntropy.concaveOn.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by ring)
  simp only [smul_eq_mul] at h
  have hmean : (1 - 2 * p) * (0 : ℝ) + 2 * p * (1/2) = p := by ring
  rw [hmean] at h
  rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, binEntropy_two_inv] at h
  simpa only [binEntropy_zero, mul_zero, zero_add] using h

theorem twoBit_entropy_margin {p : ℝ} (hpc : cStar ≤ p) (hp : p ≤ 2/5) :
    (4/5 : ℝ) * baselineMean < binEntropy p := by
  have hconst := twoBit_constant_bounds
  have hp0 : 0 ≤ p := by linarith [hconst.1]
  have hprod := mul_le_mul (show (19/50 : ℝ) ≤ p by linarith [hconst.1]) twoBit_log_two_lower
    (by norm_num : (0 : ℝ) ≤ 69/100) hp0
  have hchord := two_mul_log_two_le_binEntropy hp0 (by linarith)
  nlinarith only [hprod, hchord, hconst.2.2.2]

end Frankl
