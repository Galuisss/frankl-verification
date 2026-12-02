import Frankl.TwoBitLaw
import Frankl.TwoBitCurvature

/-! The exact KL correction in the covariance direction of a 2×2 table. -/

noncomputable section

namespace Frankl

open Real Set

def twoBitKLSlope (p t δ : ℝ) : ℝ := ∑ z : TwoBit,
  twoBitSign z * (log (twoBitCell p t δ z) - log (twoBitProductCell p t z) + 1)

def twoBitKLCurvature (p t δ : ℝ) : ℝ := ∑ z : TwoBit, 1 / twoBitCell p t δ z

theorem twoBitCell_hasDeriv (p t δ : ℝ) (z : TwoBit) :
    HasDerivAt (fun x => twoBitCell p t x z) (twoBitSign z) δ := by
  have heq : (fun x => twoBitCell p t x z) = fun x => twoBitProductCell p t z + twoBitSign z * x :=
    funext (fun x => twoBitCell_affine p t x z)
  rw [heq]
  simpa only [id_eq, mul_one] using ((hasDerivAt_id δ).const_mul (twoBitSign z)).const_add (twoBitProductCell p t z)

theorem twoBitKL_hasDeriv (p t δ : ℝ) (hP : ∀ z, 0 < twoBitCell p t δ z) :
    HasDerivAt (twoBitKL p t) (twoBitKLSlope p t δ) δ := by
  change HasDerivAt (fun x => ∑ z : TwoBit,
    twoBitCell p t x z * (log (twoBitCell p t x z) - log (twoBitProductCell p t z)))
    (∑ z : TwoBit, twoBitSign z * (log (twoBitCell p t δ z) - log (twoBitProductCell p t z) + 1)) δ
  apply HasDerivAt.fun_sum
  intro z hz
  have hC := twoBitCell_hasDeriv p t δ z
  have h := hC.mul ((hC.log (hP z).ne').sub_const (log (twoBitProductCell p t z)))
  convert h using 1
  field_simp [(hP z).ne']

theorem twoBitKLSlope_hasDeriv (p t δ : ℝ) (hP : ∀ z, 0 < twoBitCell p t δ z) :
    HasDerivAt (twoBitKLSlope p t) (twoBitKLCurvature p t δ) δ := by
  change HasDerivAt (fun x => ∑ z : TwoBit,
    twoBitSign z * (log (twoBitCell p t x z) - log (twoBitProductCell p t z) + 1))
    (∑ z : TwoBit, 1 / twoBitCell p t δ z) δ
  apply HasDerivAt.fun_sum
  intro z hz
  have hC := twoBitCell_hasDeriv p t δ z
  have h := (((hC.log (hP z).ne').sub_const (log (twoBitProductCell p t z))).add_const 1).const_mul (twoBitSign z)
  convert h using 1
  calc
      1 / twoBitCell p t δ z = twoBitSign z ^ 2 / twoBitCell p t δ z := by rw [twoBitSign_sq]
      _ = twoBitSign z * (twoBitSign z / twoBitCell p t δ z) := by ring

@[simp] theorem twoBitKL_zero (p t : ℝ) : twoBitKL p t 0 = 0 := by
  simp [twoBitKL, twoBitProductCell]

@[simp] theorem twoBitKLSlope_zero (p t : ℝ) : twoBitKLSlope p t 0 = 0 := by
  simpa only [twoBitKLSlope, twoBitProductCell, sub_self, zero_add, mul_one] using twoBitSign_sum

theorem twoBitKLCurvature_ge (p t δ : ℝ) (hP : ∀ z, 0 < twoBitCell p t δ z) :
    16 ≤ twoBitKLCurvature p t δ := by
  have hsum := twoBitCell_total p t δ
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  have h := four_reciprocals_ge_sixteen (hP (false, false)) (hP (false, true))
    (hP (true, false)) (hP (true, true)) (by linarith only [hsum])
  unfold twoBitKLCurvature
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith only [h]

/-- Positivity is preserved along the segment from the product law to the trace law. -/
theorem twoBitCell_segment_pos {p t δ x : ℝ}
    (hQ : ∀ z, 0 < twoBitProductCell p t z) (hP : ∀ z, 0 < twoBitCell p t δ z)
    (hx : x ∈ Icc (min 0 δ) (max 0 δ)) : ∀ z, 0 < twoBitCell p t x z := by
  intro z
  have hq := hQ z
  have hp := hP z
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> dsimp [twoBitCell, twoBitProductCell] at hq hp ⊢
  all_goals
    by_cases hδ : 0 ≤ δ
    · have hx' : 0 ≤ x ∧ x ≤ δ := by simpa only [min_eq_left hδ, max_eq_right hδ, Set.mem_Icc] using hx
      linarith
    · have hδ' : δ ≤ 0 := le_of_lt (lt_of_not_ge hδ)
      have hx' : δ ≤ x ∧ x ≤ 0 := by simpa only [min_eq_right hδ', max_eq_left hδ', Set.mem_Icc] using hx
      linarith

/-- The 2×2 KL divergence is at least eight times the squared covariance parameter. -/
theorem twoBitKL_ge_eight_sq {p t δ : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (hP : ∀ z, 0 < twoBitCell p t δ z) : 8 * δ ^ 2 ≤ twoBitKL p t δ := by
  have hQ := twoBitProduct_pos hp hp1 ht ht1
  apply lower_quadratic_of_curvature (twoBitKL p t) (twoBitKLSlope p t) (twoBitKLCurvature p t) δ
  · intro x hx
    exact twoBitKL_hasDeriv p t x (twoBitCell_segment_pos hQ hP hx)
  · intro x hx
    exact twoBitKLSlope_hasDeriv p t x (twoBitCell_segment_pos hQ hP hx)
  · intro x hx
    exact twoBitKLCurvature_ge p t x (twoBitCell_segment_pos hQ hP hx)
  · exact twoBitKL_zero p t
  · exact twoBitKLSlope_zero p t

end Frankl
