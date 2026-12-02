import Frankl.Transfer

namespace Frankl
open FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Cauchy--Schwarz with a possibly vanishing weight, provided the feature
vanishes wherever the weight does. -/
theorem mean_square_over (p : FiniteLaw α) (f w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, w i = 0 → f i = 0) :
    (p.mean f)^2 ≤ p.mean w * p.mean (fun i => f i^2/w i) := by
  apply p.mean_cauchy hw (fun i => div_nonneg (sq_nonneg _) (hw i))
  intro i
  by_cases h : w i = 0
  · simp [h,hf i h]
  · rw [mul_div_cancel₀ _ h]

/-- Weighted comparison of the mean kernel vector with its diagonal. -/
theorem deficit_weighted_diagonal (p : FiniteLaw α) (X φ : α → ℝ)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) (hφ : ∀ i, 0 ≤ φ i)
    (hzero : ∀ i, φ i = 0 → X i = 0 ∨ X i = 1) :
    (pairMean p fun i j => deficit (X i) (X j)) ≤
      p.mean φ * p.mean (fun i => deficit (X i) (X i)/φ i) := by
  have H (i) := (hasSum_deficit (hx i) (hx i)).div_const (φ i)
  apply hasSum_le _ (deficit_energy p X hx) ((mean_hasSum p H).mul_left (p.mean φ))
  intro n
  have H' := mean_square_over p (fun i => kernelFeature n (X i)) φ hφ (fun i hi => by
    rcases hzero i hi with h | h <;> simp [kernelFeature,h])
  have hr (i) : kernelWeight n * kernelFeature n (X i) * kernelFeature n (X i)/φ i =
      kernelWeight n * (kernelFeature n (X i)^2 / φ i) := by ring
  simp_rw [hr, mean_smul]
  nlinarith [mul_le_mul_of_nonneg_left H' (kernelWeight_pos n).le]

/-- The independent deficit is absorbed by the entropy-weighted kernel
residual before the random cut is averaged. -/
theorem residual_lower (p : FiniteLaw α) (X φ : α → ℝ) (Q : ℝ)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) (hφ : ∀ i, 0 ≤ φ i)
    (hzero : ∀ i, φ i = 0 → X i = 0 ∨ X i = 1) :
    p.mean φ * p.mean (fun i => Q*φ i - deficit (X i) (X i)/φ i) ≤
      Q*(p.mean φ)^2 - pairMean p (fun i j => deficit (X i) (X j)) := by
  have h := deficit_weighted_diagonal p X φ hx hφ hzero
  simp only [mean_sub, mean_smul]
  nlinarith

/-- A covariance lower bound for the calibrated shared-sign response. -/
theorem covariance_bound (w : FiniteLaw β) (f a : β → ℝ) :
    (w.mean f)^2 + 2*w.mean f*w.mean a - w.mean (fun j => (a j)^2) ≤
      w.mean (fun j => (f j)^2 + 2*f j*a j) := by
  have H := w.sq_mean_le_mean_sq (fun j => f j + a j)
  simp_rw [add_sq] at H
  simp only [mean_add] at H ⊢
  nlinarith [sq_nonneg (w.mean a)]

/-- Conditional product averaging of a multiplicative amplitude. -/
theorem product_amplitude (w : FiniteLaw β) (p : β → FiniteLaw α) (T : α → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (V : α → α → ℝ) (hv : ∀ i j, L*T i*T j ≤ V i j) :
    L * ((w.mix p).mean T)^2 ≤ w.mean (fun b => pairMean (p b) V) := by
  have h (b) : L*((p b).mean T)^2 ≤ pairMean (p b) V := by
    have H := pairMean_mono (p b) hv
    rw [pairMean_product, mean_smul] at H
    simpa [sq, mul_assoc] using H
  have h' := w.mean_mono h
  rw [mean_mix]
  rw [mean_smul] at h'
  exact (mul_le_mul_of_nonneg_left (w.sq_mean_le_mean_sq _) hL).trans h'

/-- Integrating the two calibrated cross terms over conditional independent laws. -/
theorem calibration_amplitude (w : FiniteLaw β) (p : β → FiniteLaw α) (φ A : α → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (V : α → α → ℝ)
    (hv : ∀ i j, L*(φ i*φ j + φ i*A j + A i*φ j) ≤ V i j) :
    L * (((w.mix p).mean φ)^2 + 2*(w.mix p).mean φ*(w.mix p).mean A -
      (w.mix p).mean (fun i => A i^2)) ≤ w.mean (fun b => pairMean (p b) V) := by
  have h (b) : L*(((p b).mean φ)^2 + 2*(p b).mean φ*(p b).mean A) ≤ pairMean (p b) V := by
    have H := pairMean_mono (p b) hv
    have hsplit (P : FiniteLaw α) : (pairMean P fun i j => L*(φ i*φ j + φ i*A j + A i*φ j)) =
        L*(pairMean P (fun i j => φ i*φ j) + pairMean P (fun i j => φ i*A j)
        + pairMean P (fun i j => A i*φ j)) := by
      simp only [pairMean, mean_smul, mean_add]
    rw [hsplit] at H
    simp only [pairMean_product] at H
    linarith only [H]
  have h' := w.mean_mono h
  rw [mean_smul] at h'
  apply le_trans _ h'
  apply mul_le_mul_of_nonneg_left _ hL
  repeat rw [mean_mix]
  have H := covariance_bound w (fun b => (p b).mean φ) (fun b => (p b).mean A)
  have H' := w.mean_mono fun b => (p b).sq_mean_le_mean_sq A
  linarith

end Frankl
