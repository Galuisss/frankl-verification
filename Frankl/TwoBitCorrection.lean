import Frankl.TwoBitKL
import Frankl.TwoBitAlgebra
import Frankl.BudgetCompletion

/-! The KL correction and the trace-gain interface for the two-bit law. -/

noncomputable section

namespace Frankl

open Real

theorem twoBitGain_eq_traceGain (p t δ : ℝ) (h : ∀ z, 0 ≤ twoBitCell p t δ z) :
    twoBitGain p t δ = FiniteLaw.traceGain (twoBitLaw p t δ h)
      (((twoBitLaw p t δ h).prod (twoBitLaw p t δ h)).map twoBitOr) := by
  unfold twoBitGain FiniteLaw.traceGain
  apply Finset.sum_congr rfl
  intro z hz
  rw [twoBitUnion_mass]
  rfl

theorem twoBitKL_eq_log_ratio {p t δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (hP : ∀ z, 0 < twoBitCell p t δ z) :
    twoBitKL p t δ = ∑ z : TwoBit,
      twoBitCell p t δ z * log (twoBitCell p t δ z / twoBitProductCell p t z) := by
  unfold twoBitKL
  apply Finset.sum_congr rfl
  intro z hz
  rw [Real.log_div (hP z).ne' (twoBitProduct_pos hp hp1 ht ht1 z).ne']

/-- Quantitative covariance correction in the joint two-bit trace gain. -/
theorem twoBitGain_lower {p t δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (hP : ∀ z, 0 < twoBitCell p t δ z) :
    dOne p + dOne t - δ + (8 - 2 / (p * t)) * δ ^ 2 - δ ^ 3 / twoBitK p t ≤ twoBitGain p t δ := by
  have hKL := twoBitKL_ge_eight_sq hp hp1 ht ht1 hP
  have hR := twoBitUnion_logRatio_le hp hp1 ht ht1 hP
  rw [twoBitGain_decompose hp hp1 ht ht1 δ]
  calc
    _ = dOne p + dOne t + 8 * δ ^ 2 - (δ + 2 * δ ^ 2 / (p * t) + δ ^ 3 / twoBitK p t) := by ring
    _ ≤ _ := by linarith only [hKL, hR]

theorem twoBit_trace_entropy_margin {p t δ : ℝ} (hP : ∀ z, 0 < twoBitCell p t δ z)
    (hpc : cStar ≤ p) (hp : p ≤ 2/5) :
    (4/5 : ℝ) * baselineMean < (twoBitLaw p t δ (fun z => (hP z).le)).entropy := by
  have hpos : 0 ≤ p := by linarith [twoBit_constant_bounds.1]
  exact (twoBit_entropy_margin hpc hp).trans_le
    (twoBitLaw_entropy_ge_binEntropy p t δ (fun z => (hP z).le) hpos (by linarith))

end Frankl
