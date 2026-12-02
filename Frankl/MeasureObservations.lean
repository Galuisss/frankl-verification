import Frankl.TwoObservations
import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Frankl
open MeasureTheory ProbabilityTheory Set
noncomputable section

/-- Interpolating two affine minorants and integrating over a single
conditional law cancels the term proportional to the posterior increment. -/
theorem two_observations_integral {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (X h N : α → ℝ) (m : ℝ)
    (ix : Integrable X μ) (ih : Integrable h μ) (iN : Integrable N μ)
    (a F k : ι → ℝ) (l r : ι) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (ha : (∫ i, X i ∂μ) = (1-v)*a l+v*a r)
    (hN : ∀ j i, F j + k j*(X i-a j) + N i ≤ (a j-m)*h i) :
    earlyValue v (a l) (a r) (F l) (F r) (k l) (k r) + (∫ i, N i ∂μ) ≤
      ((∫ i, X i ∂μ)-m) * ∫ i, h i ∂μ := by
  let s := (1-v)*a l+v*a r
  let t := (1-v)*k l+v*k r
  let E := earlyValue v (a l) (a r) (F l) (F r) (k l) (k r)
  have pointwise (i) : E + N i + t*(X i-s) ≤ (s-m)*h i :=
    interpolate_potentials hv (hN l i) (hN r i)
  have iL : Integrable (fun i => E+N i) μ := (integrable_const E).add iN
  have iX : Integrable (fun i => X i-s) μ := ix.sub (integrable_const s)
  have H := integral_mono (iL.add (iX.const_mul t)) (ih.const_mul (s-m)) pointwise
  change (∫ i,E+N i+t*(X i-s) ∂μ) ≤ ∫ i,(s-m)*h i ∂μ at H
  rw [integral_add (f:=fun i => E+N i) (g:=fun i => t*(X i-s)) iL (iX.const_mul t),
      integral_add (integrable_const E) iN,integral_const_mul,integral_const_mul,
      integral_sub ix (integrable_const s)] at H
  simpa [ha,s,E] using H

/-- The two-observation inequality for any mixture of posterior laws.
The index and interpolation weight may depend on the early observation. -/
theorem kernel_two_observations {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (κ : Kernel β α) [IsMarkovKernel κ]
    (X h N : α → ℝ) (m : ℝ) (ix : ∀ y, Integrable X (κ y))
    (ih : ∀ y, Integrable h (κ y)) (iN : ∀ y, Integrable N (κ y))
    (a F k : ι → ℝ) (l r : β → ι) (v : β → ℝ) (hv : ∀ y, v y ∈ Icc (0:ℝ) 1)
    (ha : ∀ y, (∫ i,X i ∂κ y) = (1-v y)*a (l y)+v y*a (r y))
    (hN : ∀ j i, F j + k j*(X i-a j) + N i ≤ (a j-m)*h i)
    (iE : Integrable (fun y => earlyValue (v y) (a (l y)) (a (r y)) (F (l y)) (F (r y)) (k (l y)) (k (r y))) ν)
    (iN' : Integrable (fun y => ∫ i,N i ∂κ y) ν)
    (iT : Integrable (fun y => ((∫ i,X i ∂κ y)-m)*(∫ i,h i ∂κ y)) ν) :
    (∫ y, earlyValue (v y) (a (l y)) (a (r y)) (F (l y)) (F (r y)) (k (l y)) (k (r y)) ∂ν)
      + (∫ y, ∫ i, N i ∂κ y ∂ν) ≤ ∫ y, ((∫ i,X i ∂κ y)-m)*(∫ i,h i ∂κ y) ∂ν := by
  rw [← integral_add iE iN']
  exact integral_mono (iE.add iN') iT fun y => two_observations_integral (κ y) X h N m
    (ix y) (ih y) (iN y) a F k (l y) (r y) (hv y) (ha y) hN

end
end Frankl
