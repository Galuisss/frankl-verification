import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Frankl
open Set Real

noncomputable def contactEquation (x : ℝ) := (1-x)*log (1-x) + x*log (1+x)

@[simp] theorem contact_zero : contactEquation 0 = 0 := by simp [contactEquation]

theorem contact_continuous : ContinuousOn contactEquation (Icc 0 1) := by
  have he : contactEquation = fun x => -Real.negMulLog (1-x) + x * log (1+x) := by
    funext x; unfold contactEquation Real.negMulLog; ring
  rw [he]
  apply ContinuousOn.add
  · exact (continuous_negMulLog.comp (continuous_const.sub continuous_id)).neg.continuousOn
  · exact continuousOn_id.mul ((continuousOn_const.add continuousOn_id).log fun x hx => by
      change 1+x ≠ 0; linarith [hx.1])

theorem contact_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv contactEquation x = log (1+x) - log (1-x) - 1 + x/(1+x) := by
  have hm := (hasDerivAt_id x).const_sub 1
  have hp := (hasDerivAt_id x).const_add 1
  have hm0 : 1-x ≠ 0 := by linarith [hx.2]
  have hp0 : 1+x ≠ 0 := by linarith [hx.1]
  have H := (hm.mul (hm.log hm0)).add ((hasDerivAt_id x).mul (hp.log hp0))
  change deriv (fun x : ℝ => (1-x)*log (1-x) + x*log (1+x)) x = _
  refine H.deriv.trans ?_
  simp only [id_eq]
  field_simp
  ring

theorem contact_strictConvex : StrictConvexOn ℝ (Icc 0 1) contactEquation := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc ..) contact_continuous
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [contact_deriv hx, contact_deriv hy]
  have h₁ : log (1+x) < log (1+y) := Real.log_lt_log (by linarith [hx.1]) (by linarith)
  have h₂ : log (1-y) < log (1-x) := Real.log_lt_log (by linarith [hy.2]) (by linarith)
  have h₃ : x / (1+x) < y / (1+y) := by
    rw [div_lt_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])]
    nlinarith
  linarith

theorem contact_root_unique {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hfx : contactEquation x = 0) (hfy : contactEquation y = 0) : x = y := by
  have excl {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
      (fu : contactEquation u = 0) (fv : contactEquation v = 0) : ¬ u < v := by
    intro h
    have H := contact_strictConvex.secant_strict_mono_aux1
      (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hv) hu.1 h
    simp [fu, fv] at H
  exact le_antisymm (le_of_not_gt (excl hy hx hfy hfx)) (le_of_not_gt (excl hx hy hfx hfy))

end Frankl
