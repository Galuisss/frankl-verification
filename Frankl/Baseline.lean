import Frankl.ContactBounds
import Frankl.Kernel
import Frankl.Interpolation

namespace Frankl
open Real
noncomputable section

def tau := (1/2-contactRoot^2) / (contactRoot^2*(1-contactRoot)^2)
def baseResponse (x : ℝ) := sqrt tau * x * (1-x)
def diagonalInput (x : ℝ) := x^2 + (baseResponse x)^2
def phi (x : ℝ) := sqrt (binEntropy (diagonalInput x)/log 2)

theorem tau_bounds : 0 < tau ∧ tau < 1/2 := by
  have h := contactRoot_mem
  norm_num [contactLo,contactHi] at h
  have h₀ : (0.6909:ℝ) ≤ contactRoot := by linarith [h.1]
  have h₁ : contactRoot ≤ (0.69092:ℝ) := by linarith [h.2]
  have hr : 0 < contactRoot := by linarith
  have hs : 0 < 1-contactRoot := by linarith
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.6909) h₀ 2
  have hu := pow_le_pow_left₀ hr.le h₁ 2
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-0.69092) (sub_le_sub_left h₁ 1) 2
  have hd : 0 < contactRoot^2*(1-contactRoot)^2 := by positivity
  constructor
  · exact div_pos (by linarith) hd
  · rw [tau, div_lt_iff₀ hd]
    nlinarith [mul_le_mul hl hp (by norm_num : 0 ≤ (1-0.69092:ℝ)^2) (sq_nonneg _)]

theorem baseResponse_admissible {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : IsResponse x (baseResponse x) := by
  have hτ : sqrt tau ≤ 1 := Real.sqrt_le_one.mpr (by linarith [tau_bounds.2])
  have hs := sub_nonneg.mpr hx.2
  have h := mul_le_mul_of_nonneg_right hτ hx.1
  rw [one_mul] at h
  have hx' : sqrt tau * x ≤ 1 := h.trans hx.2
  refine ⟨mul_nonneg (mul_nonneg (sqrt_nonneg _) hx.1) hs, ?_, ?_⟩
  · exact (mul_le_of_le_one_right (mul_nonneg (sqrt_nonneg _) hx.1) (by linarith [hx.1])).trans h
  · exact mul_le_of_le_one_left hs hx'

theorem diagonalInput_eq (x : ℝ) : diagonalInput x = x^2*(1+tau*(1-x)^2) := by
  unfold diagonalInput baseResponse
  rw [mul_pow, mul_pow, sq_sqrt tau_bounds.1.le]
  ring

theorem diagonalInput_unit {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : diagonalInput x ∈ Set.Icc (0:ℝ) 1 := by
  simpa [diagonalInput,sq] using (baseResponse_admissible hx).joint (baseResponse_admissible hx)

theorem diagonalInput_root : diagonalInput contactRoot = 1/2 := by
  have h := contactRoot_mem
  norm_num [contactLo,contactHi] at h
  have hr : contactRoot ≠ 0 := by linarith [h.1]
  have hv : 1-contactRoot ≠ 0 := by linarith [h.2]
  rw [diagonalInput_eq,tau]
  field_simp
  ring

theorem phi_unit {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : phi x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sqrt_nonneg _, sqrt_le_one.mpr ((div_le_one (log_pos (by norm_num))).mpr binEntropy_le_log_two)⟩

theorem deficit_diag {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    deficit x x = (1-x)*((1+x)*log (1+x)+(1-x)*log (1-x)) := by
  rcases eq_or_lt_of_le hx.1 with h|h
  · simp [← h, deficit]
  rcases eq_or_lt_of_le hx.2 with h'|h'
  · simp [h', deficit]
  have h1 : (1-x) ≠ 0 := (sub_pos.mpr h').ne'
  have h2 : (1+x) ≠ 0 := by linarith
  simp only [deficit, binEntropy, log_inv]
  rw [log_mul h.ne' h.ne', show 1-x*x=(1-x)*(1+x) by ring, log_mul h1 h2]
  ring

theorem deficit_at_contact : deficit contactRoot contactRoot = (1-contactRoot)*log (1+contactRoot) := by
  have h := contactRoot_mem
  norm_num [contactLo, contactHi] at h
  rw [deficit_diag ⟨by linarith [h.1], by linarith [h.2]⟩]
  have hr := contactRoot_eq_zero
  unfold contactEquation at hr
  linear_combination (1-contactRoot)*hr

theorem deficit_le_product {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    deficit x y ≤ x*y := by
  have he (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
      kernelFeature n v ∈ Set.Icc (0:ℝ) v := by
    unfold kernelFeature
    exact ⟨sub_nonneg.mpr (by simpa using pow_le_pow_of_le_one hv.1 hv.2 (show 1 ≤ n+2 by omega)),
      sub_le_self _ (pow_nonneg hv.1 _)⟩
  have H := hasSum_kernelWeight.mul_right (x*y)
  rw [one_mul] at H
  apply hasSum_le _ (hasSum_deficit hx hy) H
  intro n
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (he _ hx n).2 (he _ hy n).2 (he _ hy n).1 hx.1)
    (kernelWeight_pos n).le

theorem deficit_diag_le_entropy {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    deficit x x ≤ x*binEntropy x := by
  have H := strictConcave_binEntropy.concaveOn.2 hx
    (Set.left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hx.1
    (sub_nonneg.mpr hx.2) (show x+(1-x)=1 by ring)
  simp only [smul_eq_mul, binEntropy_zero, mul_zero, add_zero] at H
  unfold deficit
  linarith

end
end Frankl
