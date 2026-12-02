import Frankl.Baseline
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Frankl
open Real Set
noncomputable section

def logSlope (t : ℝ) := log (1-t)-log t
def logEntropySlope (t : ℝ) := logSlope t / binEntropy t
def logEntropyCurvature (t : ℝ) :=
  ((-1/(t*(1-t))) * binEntropy t - (logSlope t)^2)/(binEntropy t)^2

theorem logEntropy_hasDeriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => log (binEntropy x)) (logEntropySlope t) t :=
  (hasDerivAt_binEntropy ht.1.ne' ht.2.ne).log (binEntropy_pos ht.1 ht.2).ne'

theorem logEntropySlope_hasDeriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt logEntropySlope (logEntropyCurvature t) t := by
  have h0 := ht.1.ne'
  have h1 := (sub_pos.mpr ht.2).ne'
  have hs : HasDerivAt logSlope (-1/(t*(1-t))) t := by
    have H := (((hasDerivAt_id t).const_sub 1).log h1).sub (Real.hasDerivAt_log h0)
    convert H using 1
    · rfl
    change -1/(t*(1-t)) = (-1)/(1-t)-t⁻¹
    field_simp
    ring
  have H := hs.div (hasDerivAt_binEntropy h0 ht.2.ne) (binEntropy_pos ht.1 ht.2).ne'
  convert H using 1
  · rfl
  unfold logEntropyCurvature logSlope
  ring

theorem logEntropyCurvature_neg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : logEntropyCurvature t < 0 := by
  have h := binEntropy_pos ht.1 ht.2
  have hden := mul_pos ht.1 (sub_pos.mpr ht.2)
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos h)
  exact sub_neg_of_lt (lt_of_lt_of_le (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hden) h)
    (sq_nonneg _))

/-- Uniform exponential estimates used in the mixed logarithmic derivative. -/
private theorem exp_moment_bounds {v : ℝ} (hv : 0 ≤ v) :
    v/exp v ≤ 3/8 ∧ v^2/exp v ≤ 9/16 := by
  have hv₁ : v ≤ exp (v-1) := by simpa using add_one_le_exp (v-1)
  have hv₂ : v/2 ≤ exp (v/2-1) := by simpa using add_one_le_exp (v/2-1)
  have e₁ : exp (v-1)*exp 1=exp v := by rw [←exp_add]; ring_nf
  have e₂ : exp (v/2-1)^2 * exp 1^2 = exp v := by
    rw [← mul_pow, ← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
  have e := exp_one_gt_d9
  have A := mul_le_mul_of_nonneg_right hv₁ (exp_pos 1).le
  have B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hv₂ 2) (sq_nonneg (exp 1))
  rw [e₁] at A
  rw [e₂] at B
  constructor
  · apply (div_le_iff₀ (exp_pos v)).mpr
    nlinarith [mul_nonneg hv (show 0 ≤ exp 1-8/3 by linarith)]
  · apply (div_le_iff₀ (exp_pos v)).mpr
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) (show 8/3 ≤ exp 1 by linarith) 2
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr he)]

theorem logEntropy_curvature_bound {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1/2) :
    (1+t)*logEntropySlope t ≤ -t*logEntropyCurvature t := by
  have ht : t < 1 := by linarith
  have hpos := sub_pos.mpr ht
  let v := logSlope t
  let b := -log (1-t)
  have hv : 0 ≤ v := by
    apply sub_nonneg.mpr
    exact log_le_log h₀ (by linarith)
  have he : exp v = (1-t)/t := by
    rw [show v = log (1-t)-log t from rfl, exp_sub, exp_log hpos, exp_log h₀]
  have hh : binEntropy t = t*v+b := by
    simp only [v,b,logSlope,binEntropy,log_inv]; ring
  have hbl : t ≤ b := by
    have H := log_le_sub_one_of_pos hpos
    dsimp [b]; linarith
  have hbu : b ≤ t/(1-t) := by
    have H := one_sub_inv_le_log_of_pos hpos
    dsimp [b]
    calc _ ≤ (1-t)⁻¹-1 := by linarith
         _ = _ := by field_simp; ring
  obtain ⟨H₁,H₂⟩ := exp_moment_bounds hv
  rw [he, div_div_eq_mul_div] at H₁ H₂
  have hv₁ := (div_le_iff₀ hpos).mp H₁
  have hv₂ := (div_le_iff₀ hpos).mp H₂
  have hbu' := (le_div_iff₀ hpos).mp hbu
  have hhpos := binEntropy_pos h₀ ht
  unfold logEntropySlope logEntropyCurvature
  change (1+t)*(v/binEntropy t) ≤ -t*(((-1/(t*(1-t)))*binEntropy t-v^2)/(binEntropy t)^2)
  field_simp [h₀.ne',hpos.ne',hhpos.ne']
  rw [hh]
  have hp := mul_nonneg (sub_nonneg.mpr hbl) (show 0 ≤ t by linarith)
  have Hneg := mul_nonneg (show 0 ≤ (1+t)*v by positivity) (sub_nonneg.mpr hbu')
  nlinarith [mul_nonneg h₀.le Hneg,
    mul_nonneg (mul_nonneg h₀.le (sq_nonneg v)) (sq_nonneg t),
    mul_nonneg h₀.le (sub_nonneg.mpr hv₁),
    mul_nonneg h₀.le (sub_nonneg.mpr hv₂),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hv₁),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hv₂)]

end
end Frankl
