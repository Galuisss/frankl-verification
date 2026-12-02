import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Frankl
open Finset Filter
open scoped Topology

/-- Independent-union deficit for absence probabilities. -/
noncomputable def deficit (x y : ℝ) :=
  x * Real.binEntropy y + y * Real.binEntropy x - Real.binEntropy (x*y)

noncomputable def kernelWeight (n : ℕ) : ℝ := 1 / (((n:ℝ)+1) * (n+2))
def kernelFeature (n : ℕ) (x : ℝ) := x - x^(n+2)

theorem kernelWeight_pos (n : ℕ) : 0 < kernelWeight n := by unfold kernelWeight; positivity

theorem hasSum_kernelWeight : HasSum kernelWeight 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (kernelWeight_pos i).le) 1).2
  have h (n : ℕ) : ∑ i ∈ range n, kernelWeight i = 1 - 1 / ((n:ℝ)+1) := by
    calc
      _ = ∑ i ∈ range n, ((1/((i:ℝ)+1)) - 1/((↑(i+1):ℝ)+1)) := by
        apply sum_congr rfl
        intro i _
        unfold kernelWeight
        push_cast
        field_simp
        ring
      _ = _ := by simpa using sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+1)) n
  simp_rw [h]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem hasSum_kernelWeight_pow {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => kernelWeight n * x^(n+2)) (x - Real.negMulLog (1-x)) := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · subst x
    simpa using hasSum_kernelWeight
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by simpa [abs_of_nonneg hx.1] using h)
  have hshift := (hasSum_nat_add_iff' 1).2 hl
  simp at hshift
  have H := (hl.mul_left x).sub hshift
  convert H.congr_fun (g := fun n => kernelWeight n * x^(n+2)) (fun n => ?_) using 1
  · unfold Real.negMulLog
    ring
  · unfold kernelWeight
    try rw [show (n:ℝ)+1+1=n+2 by ring]
    field_simp
    ring

/-- The power-series representation holds up to all four sides of the square. -/
theorem hasSum_deficit {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => kernelWeight n * kernelFeature n x * kernelFeature n y) (deficit x y) := by
  have hxy : x*y ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hx.1 hy.1, (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa using hy.2)⟩
  have h := (((hasSum_kernelWeight.mul_left (x*y)).sub
    ((hasSum_kernelWeight_pow hy).mul_left x)).sub
    ((hasSum_kernelWeight_pow hx).mul_left y)).add (hasSum_kernelWeight_pow hxy)
  convert h.congr_fun (g := fun n => kernelWeight n * kernelFeature n x * kernelFeature n y)
    (fun n => ?_) using 1
  · simp only [deficit, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_mul]
    ring
  · simp only [kernelFeature, mul_pow]
    ring

/-- For arbitrary real coefficients on any finite set, the deficit matrix
has a nonnegative quadratic form. -/
theorem deficit_positiveSemidefinite {ι : Type*} [Fintype ι] (x c : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ∑ i, ∑ j, c i * c j * deficit (x i) (x j) := by
  have H := hasSum_sum (s := (univ : Finset ι)) fun i _ =>
    hasSum_sum (s := (univ : Finset ι)) fun j _ =>
      (hasSum_deficit (hx i) (hx j)).mul_left (c i * c j)
  rw [← H.tsum_eq]
  apply tsum_nonneg
  intro n
  let u := fun i => c i * kernelFeature n (x i)
  have heq : ∑ i, ∑ j, c i * c j * (kernelWeight n * kernelFeature n (x i) * kernelFeature n (x j))
      = kernelWeight n * (∑ i, u i)^2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [u]
    ring
  exact heq ▸ mul_nonneg (kernelWeight_pos n).le (sq_nonneg _)

end Frankl
