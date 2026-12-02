import Frankl.CertificateCoarseBoxes
import Mathlib.Tactic.Positivity

namespace Frankl.Certificate

private def gridShape (y : ℚ) : ℚ := y*y*(3-2*y)

private theorem gridShape_bounds {y : ℚ} (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ gridShape y ∧ gridShape y ≤ 1 := by
  have h₁ := mul_nonneg (sq_nonneg y) (show 0 ≤ 3-2*y by linarith)
  have h₂ := mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 1+2*y by linarith)
  dsimp [gridShape]
  constructor <;> nlinarith

private theorem gridShape_lt_one {y : ℚ} (hy : 0 ≤ y ∧ y < 1) : gridShape y < 1 := by
  have h := mul_pos (sq_pos_of_pos (show 0 < 1-y by linarith))
    (show 0 < 1+2*y by linarith)
  dsimp [gridShape]
  nlinarith

private theorem gridShape_strict {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    gridShape a < gridShape b := by
  have ha1 : a ≤ 1 := le_trans hab.le hb
  have hb0 : 0 ≤ b := ha.trans hab.le
  have h₁ := mul_nonneg ha (sub_nonneg.mpr ha1)
  have h₂ := mul_nonneg hb0 (sub_nonneg.mpr hb)
  have hB : 0 < 3*(a+b)-2*(a^2+a*b+b^2) := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  have h := mul_pos (sub_pos.mpr hab) hB
  dsimp [gridShape]
  nlinarith

private theorem grid_parameter (i : ℕ) :
    (0 : ℚ) ≤ ((i%768 : ℕ) : ℚ)/768 ∧ ((i%768 : ℕ) : ℚ)/768 < 1 := by
  constructor
  · positivity
  · apply (div_lt_one₀ (by norm_num : (0 : ℚ) < 768)).2
    exact_mod_cast Nat.mod_lt i (by norm_num : (0 : ℕ) < 768)

/-- The graded rational grid is strictly ordered, including across original spans. -/
theorem fineBoundary_strictMono : StrictMono fineBoundary := by
  intro i j hij
  have hi := grid_parameter i
  have hj := grid_parameter j
  change (((i/768 : ℕ) : ℚ)+gridShape (((i%768 : ℕ) : ℚ)/768))/200 <
    (((j/768 : ℕ) : ℚ)+gridShape (((j%768 : ℕ) : ℚ)/768))/200
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 200)).2
  have hq : i/768 ≤ j/768 := Nat.div_le_div_right hij.le
  by_cases heq : i/768 = j/768
  · have hr : i%768 < j%768 := by omega
    have hr' : ((i%768 : ℕ) : ℚ)/768 < ((j%768 : ℕ) : ℚ)/768 := by
      apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 768)).2
      exact_mod_cast hr
    have hs := gridShape_strict hi.1 hj.2.le hr'
    rw [heq]
    linarith
  · have hq' : i/768+1 ≤ j/768 := by omega
    have hqR : ((i/768 : ℕ) : ℚ)+1 ≤ ((j/768 : ℕ) : ℚ) := by exact_mod_cast hq'
    have hs := gridShape_lt_one hi
    have ht := (gridShape_bounds ⟨hj.1,hj.2.le⟩).1
    linarith

@[simp] theorem fineBoundary_zero : fineBoundary 0 = 0 := by norm_num [fineBoundary]
@[simp] theorem fineBoundary_last : fineBoundary 153600 = 1 := by norm_num [fineBoundary]

theorem fineBoundary_unit {i : ℕ} (hi : i ≤ 153600) :
    fineBoundary i ∈ Set.Icc (0 : ℚ) 1 := by
  have hlo := fineBoundary_strictMono.monotone (Nat.zero_le i)
  have hhi := fineBoundary_strictMono.monotone hi
  simpa using And.intro hlo hhi

end Frankl.Certificate
