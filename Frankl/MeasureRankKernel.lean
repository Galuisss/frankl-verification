import Frankl.RankLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! A scalar weighted kernel bound suitable for direct Bochner integration. -/

noncomputable section

namespace Frankl

open Real Set

/-- The positive-definite kernel supplies a weighted Young inequality. -/
theorem deficit_weighted_young {x y a b : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hza : a = 0 → x = 0 ∨ x = 1)
    (hzb : b = 0 → y = 0 ∨ y = 1) :
    2 * deficit x y ≤ b * (deficit x x / a) + a * (deficit y y / b) := by
  by_cases hna : a = 0
  · rcases hza hna with rfl | rfl <;> simp [hna, deficit]
  by_cases hnb : b = 0
  · rcases hzb hnb with rfl | rfl <;> simp [hnb, deficit]
  have ha0 : 0 < a := lt_of_le_of_ne ha (Ne.symm hna)
  have hb0 : 0 < b := lt_of_le_of_ne hb (Ne.symm hnb)
  let X : Bool → ℝ := fun z => if z then y else x
  let c : Bool → ℝ := fun z => if z then -a else b
  have H := deficit_positiveSemidefinite X c (fun z => by cases z <;> first | exact hx | exact hy)
  simp [X, c, deficit_symm y x] at H
  apply (mul_le_mul_iff_right₀ (mul_pos ha0 hb0)).mp
  have heq : (a * b) * (b * (deficit x x / a) + a * (deficit y y / b)) =
      b ^ 2 * deficit x x + a ^ 2 * deficit y y := by
    field_simp
  rw [heq]
  nlinarith only [H]

theorem deficit_phi_young {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    2 * deficit x y ≤ phi y * (deficit x x / phi x) + phi x * (deficit y y / phi y) :=
  deficit_weighted_young hx hy (phi_unit hx).1 (phi_unit hy).1
    (phi_zero_only hx) (phi_zero_only hy)

end Frankl
