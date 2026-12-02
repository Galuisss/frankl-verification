import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

namespace Frankl
open MeasureTheory ProbabilityTheory Real Set
noncomputable section

/-- Integral Cauchy--Schwarz in the form dictated by a pointwise Gram matrix. -/
theorem integral_square_of_pointwise {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b f g : α → ℝ} (ib : Integrable b μ) (if' : Integrable f μ) (ig : Integrable g μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (h : ∀ᵐ x ∂μ, (b x)^2 ≤ f x*g x) :
    (∫ x, b x ∂μ)^2 ≤ (∫ x, f x ∂μ)*(∫ x, g x ∂μ) := by
  have quad (u : ℝ) : 0 ≤ (∫ x, f x ∂μ)*(u*u) + (-2*∫ x, b x ∂μ)*u + ∫ x, g x ∂μ := by
    have hv : 0 ≤ ∫ x, (u*u)*f x + (-2*u)*b x + g x ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hf,hg,h] with x h₁ h₂ h₃
      by_cases hz : f x=0
      · rw [hz] at h₃ ⊢
        have hh : b x=0 := by nlinarith [sq_nonneg (b x)]
        simpa [hh] using h₂
      · have hp : 0<f x := lt_of_le_of_ne h₁ (Ne.symm hz)
        apply nonneg_of_mul_nonneg_right (a := f x) _ hp
        nlinarith [sq_nonneg (u*f x-b x)]
    rw [integral_add (f := fun x => u*u*f x+(-2*u)*b x) (g := g) ((if'.const_mul _).add (ib.const_mul _)) ig,
        integral_add (if'.const_mul _) (ib.const_mul _),integral_const_mul,integral_const_mul] at hv
    linarith only [hv]
  have H := discrim_le_zero quad
  unfold discrim at H
  linarith only [H]

private theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, f x ∈ Icc (0:ℝ) C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h x).1];exact (h x).2))

private theorem integral_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, f x ∈ Icc (0:ℝ) C) :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) C := by
  refine ⟨integral_nonneg (fun x => (h x).1),?_⟩
  simpa using integral_mono (bounded_integrable hf h) (integrable_const C (μ:=μ)) (fun x => (h x).2)

/-- Clipped conditional moment for an arbitrary Markov kernel. The inner
law is the conditional law of the late observation given the early one. -/
theorem kernel_clipped_moment {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (κ : Kernel β α) [IsMarkovKernel κ]
    (X h : α → ℝ) (mX : Measurable X) (mh : Measurable h) (M K : ℝ) (hK : 0≤K)
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : ∀ i, h i ∈ Icc (0:ℝ) M) :
    let a := fun y => ∫ i, X i ∂κ y
    let e := fun y => ∫ i, h i ∂κ y
    let b := fun i => min (sqrt (X i*h i)) (K*h i)
    (∫ y, ∫ i, b i ∂κ y ∂ν)^2 ≤
      (1-(∫ y, a y ∂ν)+K^2*(∫ y, e y ∂ν)) * ∫ y, a y * e y ∂ν := by
  let B := fun i => min (sqrt (X i*h i)) (K*h i)
  let T := fun i => min (X i) (K^2*h i)
  let avg := fun (f : α → ℝ) (y : β) => ∫ i,f i ∂κ y
  let a := avg X
  let e := avg h
  let t := avg T
  let b := avg B
  have mB : Measurable B := (continuous_sqrt.measurable.comp (mX.mul mh)).min (measurable_const.mul mh)
  have mT : Measurable T := mX.min (measurable_const.mul mh)
  have hT (i) : T i ∈ Icc (0:ℝ) 1 := ⟨le_min (hx i).1 (mul_nonneg (sq_nonneg _) (hh i).1),
    (min_le_left ..).trans (hx i).2⟩
  have hB (i) : B i ∈ Icc (0:ℝ) (K*M) := ⟨le_min (sqrt_nonneg _) (mul_nonneg hK (hh i).1),
    (min_le_right ..).trans (mul_le_mul_of_nonneg_left (hh i).2 hK)⟩
  have hs (i) : B i ^2 ≤ T i*h i := by
    dsimp only [T]
    rw [min_mul_of_nonneg _ _ (hh i).1];apply le_min
    · calc B i ^2 ≤ (sqrt (X i*h i))^2 := pow_le_pow_left₀ (hB i).1 (min_le_left ..) 2
           _ = _ := sq_sqrt (mul_nonneg (hx i).1 (hh i).1)
    · calc B i ^2 ≤ (K*h i)^2 := pow_le_pow_left₀ (hB i).1 (min_le_right ..) 2
           _ = _ := by ring
  have hsm {f : α → ℝ} (mf : Measurable f) : Measurable (avg f) :=
    mf.stronglyMeasurable.integral_kernel.measurable
  have ha (y) : a y ∈ Icc (0:ℝ) 1 := integral_bounded (κ y) mX hx
  have he (y) : e y ∈ Icc (0:ℝ) M := integral_bounded (κ y) mh hh
  have ht (y) : t y ∈ Icc (0:ℝ) 1 := integral_bounded (κ y) mT hT
  have hb (y) : b y ∈ Icc (0:ℝ) (K*M) := integral_bounded (κ y) mB hB
  have ta (y) : t y ≤ a y := integral_mono (bounded_integrable mT hT) (bounded_integrable mX hx) (fun _ => min_le_left ..)
  have te (y) : t y ≤ K^2 * e y := by
    rw [show e y = ∫ i,h i ∂κ y from rfl,←integral_const_mul]
    exact integral_mono (bounded_integrable mT hT) ((bounded_integrable mh hh).const_mul _) (fun _ => min_le_right ..)
  have hp (y) : b y^2 ≤ (1-a y+t y)*(a y*e y) := by
    have H : b y^2 ≤ t y*e y := integral_square_of_pointwise (bounded_integrable mB hB)
      (bounded_integrable mT hT) (bounded_integrable mh hh)
      (Filter.Eventually.of_forall (fun i => (hT i).1)) (Filter.Eventually.of_forall (fun i => (hh i).1))
      (Filter.Eventually.of_forall hs)
    exact H.trans (by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha y).2)
      (sub_nonneg.mpr (ta y))) (he y).1])
  have ia : Integrable a ν := bounded_integrable (hsm mX) ha
  have ie : Integrable e ν := bounded_integrable (hsm mh) he
  have it : Integrable t ν := bounded_integrable (hsm mT) ht
  have iae : Integrable (fun y => a y*e y) ν := bounded_integrable ((hsm mX).mul (hsm mh)) (C:=M)
    (fun y => ⟨mul_nonneg (ha y).1 (he y).1,(mul_le_of_le_one_left (he y).1 (ha y).2).trans (he y).2⟩)
  have H := integral_square_of_pointwise (bounded_integrable (μ:=ν) (hsm mB) hb)
    (((integrable_const 1 (μ:=ν)).sub ia).add it) iae
    (Filter.Eventually.of_forall (fun y => by change 0≤1-a y+t y; linarith [(ha y).2,(ht y).1]))
    (Filter.Eventually.of_forall (fun y => mul_nonneg (ha y).1 (he y).1)) (Filter.Eventually.of_forall hp)
  change (∫ y,b y ∂ν)^2 ≤ (1-(∫ y,a y ∂ν)+K^2*(∫ y,e y ∂ν))*(∫ y,a y*e y ∂ν)
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun y => mul_nonneg (ha y).1 (he y).1)
  change (∫ y, (1-a y)+t y ∂ν) ≤ _
  rw [integral_add (f:=fun y => 1-a y) (g:=t) ((integrable_const 1).sub ia) it,
    integral_sub (f:=fun _ => 1) (g:=a) (integrable_const 1) ia]
  have htt := integral_mono it (ie.const_mul (K^2)) te
  rw [integral_const_mul] at htt
  simpa using add_le_add_left htt (1-∫ y, a y ∂ν)

/-- Binary-entropy version of the clipped moment, for an arbitrary
conditional distribution of the late posterior given the early observation. -/
theorem conditional_entropy_clipped_moment {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (κ : Kernel β α) [IsMarkovKernel κ]
    (X : α → ℝ) (mX : Measurable X) (hx : ∀ i, X i ∈ Icc (0:ℝ) 1)
    {K : ℝ} (hK : 0 ≤ K) :
    let a := fun y => ∫ i, X i ∂κ y
    let e := fun y => ∫ i, binEntropy (X i) ∂κ y
    (∫ y, ∫ i, min (sqrt (X i * binEntropy (X i))) (K * binEntropy (X i)) ∂κ y ∂ν)^2 ≤
      (1-(∫ y, a y ∂ν)+K^2*(∫ y, e y ∂ν)) * ∫ y, a y * e y ∂ν :=
  kernel_clipped_moment ν κ X (binEntropy ∘ X) mX (binEntropy_continuous.measurable.comp mX)
    (log 2) K hK hx (fun i => ⟨binEntropy_nonneg (hx i).1 (hx i).2,binEntropy_le_log_two⟩)

end
end Frankl
