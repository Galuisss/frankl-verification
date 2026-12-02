import Frankl.MeasureRankFunctions

/-! Product integral identities for the posterior rank certificate. -/

noncomputable section

namespace Frankl

open Real Set MeasureTheory Finset

def measurePairMean (μ : Measure ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, f z.1 z.2 ∂μ.prod μ

def measureLocalFloor (μ : Measure ℝ) : ℝ :=
  let avg := fun (f : ℝ → ℝ) => ∫ x, f x ∂μ
  let t := avg phi
  let P₀ := baselineQ*t^2 - measurePairMean μ deficit
  max (max (P₀+baselineQ*(2*t*avg improvement-avg (fun x => improvement x^2)))
    (P₀+baselineQ*((avg tableAmplitude)^2-t^2))) ((avg amplitude)^2)

def measureRankFunctional (μ : Measure ℝ) (w : ℝ) : ℝ :=
  let e := ∫ x, binEntropy x ∂μ
  let U := measurePairMean μ (fun x y => binEntropy (x*y))
  (273024/10^5)*(U-e)+(3917801/10^6)*measureLocalFloor μ
    -2*(3917801/10^6)*(baselineMean-∫ x, x ∂μ)*e
    +w*(∫ x, earlyPotential x ∂μ)+(1-w)*(∫ x, latePotential x ∂μ)
    +(1-w)/2*(∫ x, amplitude x ∂μ)^2

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem measure_deficit_le_ratio (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    measurePairMean μ deficit ≤ (∫ x, phi x ∂μ)*(∫ x, deficit x x / phi x ∂μ) := by
  have hφ := rank_integrable_phi hunit
  have hd := rank_integrable_ratio hunit
  have hD := rank_integrable_deficit hunit
  have h₁ := hd.mul_prod hφ
  have h₂ := hφ.mul_prod hd
  have H := integral_mono_ae (hD.const_mul 2) (h₁.add h₂) (by
    filter_upwards [rank_unit_product_ae hunit] with z hz
    simpa only [Pi.add_apply, mul_comm] using deficit_phi_young hz.1 hz.2)
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add h₁ h₂,
    integral_prod_mul (fun x : ℝ => deficit x x / phi x) phi,
    integral_prod_mul phi (fun x : ℝ => deficit x x / phi x)] at H
  unfold measurePairMean
  nlinarith only [H]

theorem measure_residual_lower (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    (∫ x, phi x ∂μ)*(∫ x, residualFeature x ∂μ) ≤
      baselineQ*(∫ x, phi x ∂μ)^2-measurePairMean μ deficit := by
  have hφ := rank_integrable_phi hunit
  have hd := rank_integrable_ratio hunit
  have hr : (∫ x, residualFeature x ∂μ) =
      baselineQ*(∫ x, phi x ∂μ)-(∫ x, deficit x x / phi x ∂μ) := by
    unfold residualFeature
    rw [integral_sub (hφ.const_mul _) hd, integral_const_mul]
  rw [hr]
  nlinarith only [measure_deficit_le_ratio hunit]

theorem measure_deficit_as_cost (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    measurePairMean μ deficit = 2*(∫ x, x ∂μ)*(∫ x, binEntropy x ∂μ)
      -measurePairMean μ (fun x y => binEntropy (x*y)) := by
  have hi := rank_integrable_id hunit
  have he := rank_integrable_entropy hunit
  have hu := rank_integrable_union_entropy hunit
  have h₁ := hi.mul_prod he
  have h₂ := he.mul_prod hi
  unfold measurePairMean deficit
  simp_rw [show ∀ x y : ℝ, x*binEntropy y+y*binEntropy x-binEntropy (x*y) =
    (x*binEntropy y+binEntropy x*y)-binEntropy (x*y) by intros; ring]
  have hsum : Integrable (fun z : ℝ × ℝ => z.1*binEntropy z.2+binEntropy z.1*z.2) (μ.prod μ) := by
    exact h₁.add h₂
  rw [integral_sub hsum hu, integral_add h₁ h₂,
    integral_prod_mul (fun x : ℝ => x) binEntropy,
    integral_prod_mul binEntropy (fun x : ℝ => x)]
  ring

variable [IsProbabilityMeasure μ]

theorem integral_rank_features (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    (fun j => ∫ x, features x j ∂μ) =
    ![1,∫ x, x ∂μ,∫ x, binEntropy x ∂μ,∫ x, phi x ∂μ,
      ∫ x, residualFeature x ∂μ,(∫ x, earlyPotential x ∂μ)+8,
      (∫ x, latePotential x ∂μ)+8,∫ x, improvement x ∂μ,
      ∫ x, improvement x^2 ∂μ,∫ x, tableAmplitude x ∂μ,∫ x, amplitude x ∂μ] := by
  funext j
  fin_cases j <;> simp [features,
    integral_add (rank_integrable_early hunit) (integrable_const (8 : ℝ)),
    integral_add (rank_integrable_late hunit) (integrable_const (8 : ℝ))]

theorem measure_plane_lower {coeff : Fin 11 → ℝ} {v : ℝ}
    (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hlower : ∀ x ∈ Icc (0:ℝ) 1, v ≤ ∑ j, coeff j*features x j) :
    v ≤ ∑ j, coeff j*(∫ x, features x j ∂μ) := by
  have hf (j : Fin 11) : Integrable (fun x => coeff j*features x j) μ :=
    (rank_features_integrable hunit j).const_mul _
  have H := integral_mono_ae (integrable_const v)
    (integrable_finsetSum univ (fun j _ => hf j)) (by
      filter_upwards [hunit] with x hx
      exact hlower x hx)
  simpa only [integral_const, probReal_univ, one_smul,
    integral_finsetSum univ (fun j _ => hf j), integral_const_mul] using H

end Frankl
