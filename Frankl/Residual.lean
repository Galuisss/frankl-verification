import Frankl.Endpoint
import Frankl.LogEntropy

namespace Frankl
open Real Set
noncomputable section

def diagonalDerivative (x : ℝ) := 2*x*(1+tau*(1-x)*(1-2*x))
def diagonalSecond (x : ℝ) := 2+tau*(2-12*x+12*x^2)
def residualDerivative (x : ℝ) :=
  gainWeight*logSlope (diagonalInput x)*diagonalDerivative x+2*contactEquation x
def residualSecond (x : ℝ) :=
  gainWeight*(logSlope (diagonalInput x)*diagonalSecond x -
    (diagonalDerivative x)^2 / (diagonalInput x*(1-diagonalInput x))) +
    2*(log (1+x)-log (1-x)-1+x/(1+x))

theorem diagonalInput_interior {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : diagonalInput x ∈ Ioo (0:ℝ) 1 := by
  have hb := baseResponse_admissible (Ioo_subset_Icc_self hx)
  have H := mul_le_mul hb.2.1 hb.2.2 hb.1 hx.1.le
  refine ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos hx.1) (sq_nonneg _), ?_⟩
  dsimp [diagonalInput]
  nlinarith [hx.2]

theorem diagonalInput_hasDeriv (x : ℝ) : HasDerivAt diagonalInput (diagonalDerivative x) x := by
  rw [show diagonalInput = (fun x => x^2*(1+tau*(1-x)^2)) from funext diagonalInput_eq]
  have H := ((hasDerivAt_id x).pow 2).mul (((((hasDerivAt_id x).const_sub 1).pow 2).const_mul tau).const_add 1)
  convert H using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq]; unfold diagonalDerivative; ring

theorem diagonalDerivative_hasDeriv (x : ℝ) : HasDerivAt diagonalDerivative (diagonalSecond x) x := by
  have H := ((hasDerivAt_id x).const_mul 2).mul
    (((((hasDerivAt_id x).const_sub 1).const_mul tau).mul (((hasDerivAt_id x).const_mul 2).const_sub 1)).const_add 1)
  convert H using 1
  · rfl
  · simp only [Pi.mul_apply,id_eq]; unfold diagonalSecond; ring

theorem deficit_diag_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => deficit t t) (-2*contactEquation x) x := by
  have hm := (hasDerivAt_id x).const_sub 1
  have hp := (hasDerivAt_id x).const_add 1
  have hm' := (hm.log (show 1-x ≠ 0 by linarith [hx.2]))
  have hp' := (hp.log (show 1+x ≠ 0 by linarith [hx.1]))
  have H := hm.mul ((hp.mul hp').add (hm.mul hm'))
  have h₁ : HasDerivAt (fun t => (1-t)*((1+t)*log (1+t)+(1-t)*log (1-t))) (-2*contactEquation x) x := by
    convert H using 1
    · rfl
    · unfold contactEquation
      simp only [Pi.mul_apply,Pi.add_apply,id_eq]
      field_simp [show 1+x ≠ 0 by linarith [hx.1],show 1-x ≠ 0 by linarith [hx.2]]
      ring
  apply h₁.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact deficit_diag (Ioo_subset_Icc_self hy)

theorem residual_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt residualNumerator (residualDerivative x) x := by
  have hu := diagonalInput_interior hx
  have H := (((hasDerivAt_binEntropy hu.1.ne' hu.2.ne).comp x (diagonalInput_hasDeriv x)).const_mul gainWeight)
  have hd := H.sub (deficit_diag_hasDeriv hx)
  convert hd using 1
  · rfl
  · unfold residualDerivative logSlope
    ring

private theorem logSlope_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt logSlope (-1/(x*(1-x))) x := by
  have H := (((hasDerivAt_id x).const_sub 1).log (show 1-x≠0 by linarith [hx.2])).sub
    (hasDerivAt_log hx.1.ne')
  convert H using 1
  · rfl
  · change -1/(x*(1-x)) = -1/(1-x)-x⁻¹
    field_simp [hx.1.ne',show 1-x≠0 by linarith [hx.2]]
    ring

theorem residualDerivative_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt residualDerivative (residualSecond x) x := by
  have H := (((logSlope_hasDeriv (diagonalInput_interior hx)).comp x (diagonalInput_hasDeriv x)).const_mul gainWeight)
  have hd := H.mul (diagonalDerivative_hasDeriv x)
  have hm := (hasDerivAt_id x).const_sub 1
  have hp := (hasDerivAt_id x).const_add 1
  have hc := (hm.mul (hm.log (show 1-x≠0 by linarith [hx.2]))).add
    ((hasDerivAt_id x).mul (hp.log (show 1+x≠0 by linarith [hx.1])))
  have hc' : HasDerivAt contactEquation (deriv contactEquation x) x :=
    (show DifferentiableAt ℝ contactEquation x from hc.differentiableAt).hasDerivAt
  rw [contact_deriv hx] at hc'
  convert hd.add (hc'.const_mul 2) using 1
  · rfl
  · unfold residualSecond; simp only [Function.comp_apply]; ring

theorem residual_at_contact : residualNumerator contactRoot = 0 ∧ residualDerivative contactRoot = 0 := by
  simp only [residualNumerator, residualDerivative, diagonalInput_root,
    show (1/2:ℝ) = 2⁻¹ by norm_num, binEntropy_two_inv,deficit_at_contact,←baselineQ_eq,
    contactRoot_eq_zero]
  constructor
  · simp [gainWeight,baselineQ]
  · unfold logSlope
    rw [show (1-(2:ℝ)⁻¹) = 2⁻¹ by norm_num]
    ring

theorem residual_nonneg_end {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hend : x ≤ 1/65536 ∨ 1-1/65536 ≤ x) : 0 ≤ residualNumerator x := by
  have h := end_tail_budget hx hend
  have he := binEntropy_nonneg (diagonalInput_unit hx).1 (diagonalInput_unit hx).2
  unfold residualNumerator
  nlinarith [mul_nonneg (gainWeight_pos.trans' (by norm_num : (0:ℝ) ≤ 23/100)) he]

end
end Frankl
