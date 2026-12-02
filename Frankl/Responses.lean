import Frankl.Baseline
import Frankl.ContactConstants
import Frankl.EntropyCoupling

namespace Frankl
open Real
noncomputable section
attribute [local instance] Classical.propDecidable

def circleResponse (x : ℝ) := sqrt (1/2-x^2)
def calibratedResponse (x : ℝ) :=
  if 2/5 ≤ x ∧ x ≤ 1/2 then x
  else if 1/2 < x ∧ x ≤ 67/100 then circleResponse x
  else baseResponse x

def arcBand := Set.Icc (57/100:ℝ) (139/200)
def arcResponse (x : ℝ) := if x ∈ arcBand then circleResponse x else calibratedResponse x
def jointInput (f : ℝ → ℝ) (x y : ℝ) := x*y+f x*f y

def residualFeature (x : ℝ) := baselineQ*phi x-deficit x x/phi x
def improvement (x : ℝ) := (58/100) *
  (sqrt (binEntropy (jointInput calibratedResponse x x)/log 2)-phi x)
def amplitude (x : ℝ) := if x ∈ arcBand then sqrt (baselineQ-deficit x x)
  else sqrt (phi x*(residualFeature x+2*baselineQ*improvement x))

theorem circle_admissible {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    IsResponse x (circleResponse x) := by
  refine ⟨sqrt_nonneg _, (sqrt_le_left (by linarith)).2 ?_, (sqrt_le_left (by linarith)).2 ?_⟩
  · nlinarith [sq_nonneg (x-1/2),mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+1/2 by linarith)]
  · nlinarith [sq_nonneg (x-1/2)]

theorem base_admissible : AdmissibleResponse baseResponse := by
  intro x hx
  have h := baseResponse_admissible hx
  exact ⟨h.1, le_min h.2.1 h.2.2⟩

theorem calibrated_admissible : AdmissibleResponse calibratedResponse := by
  intro x hx
  unfold calibratedResponse
  split_ifs with hl hc
  · exact ⟨hx.1, le_min le_rfl (by linarith [hl.2])⟩
  · have h := circle_admissible hc.1.le hx.2
    exact ⟨h.1, le_min h.2.1 h.2.2⟩
  · exact base_admissible x hx

theorem arc_admissible : AdmissibleResponse arcResponse := by
  intro x hx
  unfold arcResponse
  split_ifs with hj
  · change 57/100 ≤ x ∧ x ≤ 139/200 at hj
    have h := circle_admissible (show 1/2 ≤ x by linarith [hj.1]) hx.2
    exact ⟨h.1, le_min h.2.1 h.2.2⟩
  · exact calibrated_admissible x hx

theorem circle_diag {x : ℝ} (hx : 1/2 ≤ x) (hhi : x ≤ 139/200) :
    jointInput circleResponse x x = 1/2 := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ x by linarith) hhi 2
  unfold jointInput circleResponse
  rw [← sq, ← sq (Real.sqrt _), Real.sq_sqrt (by linarith)]
  ring

theorem base_le_linear {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    baseResponse x ≤ x := (baseResponse_admissible hx).2.1

theorem diagonalInput_mono : MonotoneOn diagonalInput (Set.Icc (0:ℝ) 1) := by
  have eqn : diagonalInput = fun x : ℝ => x^2*(1+tau*(1-x)^2) := funext diagonalInput_eq
  rw [eqn]
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (by fun_prop) (by fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  have h₁ := ((hasDerivAt_id x).const_sub 1).pow 2
  have h₂ := ((hasDerivAt_id x).pow 2).mul ((h₁.const_mul tau).const_add 1)
  have hd : deriv (fun x : ℝ => x^2*(1+tau*(1-x)^2)) x =
      2*x*(1+tau*(1-x)*(1-2*x)) := by
    refine h₂.deriv.trans ?_
    simp only [Pi.pow_apply, id_eq]
    ring
  rw [hd]
  apply mul_nonneg (by linarith [hx.1])
  have hp : 0 ≤ tau*(1-x) := mul_nonneg tau_bounds.1.le (by linarith [hx.2])
  have hmax : tau*(1-x) ≤ 1 := le_trans
    (mul_le_of_le_one_right tau_bounds.1.le (by linarith [hx.1])) (by linarith [tau_bounds.2])
  nlinarith [mul_nonneg hp (show 0 ≤ 2-2*x by linarith [hx.2])]

theorem improvement_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ improvement x := by
  unfold improvement
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  apply sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
  unfold jointInput calibratedResponse
  split_ifs with hl hc
  · apply binEntropy_strictMonoOn.monotoneOn
    · exact ⟨(diagonalInput_unit hx).1, by
        have h := base_le_linear hx
        have hb := (baseResponse_admissible hx).1
        have h' := pow_le_pow_left₀ hb h 2
        have hs := pow_le_pow_left₀ hx.1 hl.2 2
        dsimp [diagonalInput]; nlinarith⟩
    · constructor
      · nlinarith [sq_nonneg x]
      · nlinarith [pow_le_pow_left₀ hx.1 hl.2 2]
    · dsimp [diagonalInput]
      have hh := pow_le_pow_left₀ (baseResponse_admissible hx).1 (base_le_linear hx) 2
      nlinarith
  · have HD := circle_diag hc.1.le (show x ≤ 139/200 by linarith [hc.2])
    unfold jointInput at HD
    rw [HD,show (1/2:ℝ) = 2⁻¹ by norm_num, binEntropy_two_inv]
    exact binEntropy_le_log_two
  · simp [diagonalInput,sq]

end
end Frankl
