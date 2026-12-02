import Frankl.CertificateDerivativeCheck

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate Set Real

noncomputable def derivativeFunction (kind : Fin 3) : ℝ → ℝ :=
  if kind.val=0 then residualFeature
  else if kind.val=1 then residualNumerator
  else fun x => baselineQ-deficit x x

noncomputable def derivativeValue (kind : Fin 3) (x : ℝ) : ℝ :=
  if kind.val=0 then residualFeatureSlope x
  else if kind.val=1 then residualDerivative x
  else 2*contactEquation x

private theorem derivativeFunction_hasDeriv (kind : Fin 3) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (derivativeFunction kind) (derivativeValue kind x) x := by
  fin_cases kind
  · exact residualFeatureSlope_hasDeriv hx
  · exact residual_hasDeriv hx
  · convert (deficit_diag_hasDeriv hx).const_sub baselineQ using 1 <;>
      simp only [derivativeFunction,derivativeValue,Fin.val_mk] <;> norm_num <;> ring

private theorem derivativeBox_sound {kind : Fin 3} {a b : ℚ} {x : ℝ}
    (ha : 0≤a) (hb : b≤1) (hx : Encloses a b x) :
    (derivativeBox kind a b).Holds (derivativeValue kind x) := by
  fin_cases kind
  · exact residualFeatureSlopeBox_sound ha hb hx
  · exact residualSlopeBox_sound ha hb hx
  · simpa [derivativeBox,derivativeValue] using
      (holds_point 2).times (contactBox_sound (holds_endpoints hx))

/-- A signed rational derivative enclosure certifies an actual monotonicity cell. -/
theorem checked_derivative_cell {kind : Fin 3} {a b : ℚ} {S : Box} {increasing : Bool}
    (ha : 0<a) (hb : b<1) (hS : S=derivativeBox kind a b)
    (hcheck : checkSlopeSign increasing S=true) :
    BoolMonotoneOn (derivativeFunction kind) (a:ℝ) b increasing := by
  apply boolMonotoneOn_of_box_derivative (S := S) (f' := derivativeValue kind)
  · intro x hx
    apply derivativeFunction_hasDeriv kind
    exact ⟨(Rat.cast_pos.mpr ha).trans_le hx.1,
      hx.2.trans_lt (by exact_mod_cast hb)⟩
  · intro x hx
    rw [hS]
    exact derivativeBox_sound ha.le hb.le hx
  · exact hcheck

end Frankl.CertificateFeature
