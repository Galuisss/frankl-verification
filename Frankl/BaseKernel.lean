import Frankl.LogEntropy
import Frankl.Responses

namespace Frankl
open Real Set
noncomputable section

private def I (x y : ℝ) := x*y*(1+tau*(1-x)*(1-y))
private def factor (x y : ℝ) := 1+tau*(1-y)*(1-2*x)
private def Ix (x y : ℝ) := y*factor x y
private def Ixy (x y : ℝ) := 1+tau*(1-2*x)*(1-2*y)

private theorem joint_eq_I (x y : ℝ) : jointInput baseResponse x y = I x y := by
  unfold jointInput baseResponse I
  linear_combination x*(1-x)*y*(1-y)*(sq_sqrt tau_bounds.1.le)

private theorem I_comm (x y : ℝ) : I x y = I y x := by unfold I; ring

private theorem I_unit {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    I x y ∈ Ioo (0:ℝ) 1 := by
  have h := baseResponse_admissible (Ioo_subset_Icc_self hx)
  have h' := baseResponse_admissible (Ioo_subset_Icc_self hy)
  rw [← joint_eq_I]
  unfold jointInput
  have hp := mul_le_mul h.2.1 h'.2.2 h'.1 hx.1.le
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos hx.1 hy.1) (mul_nonneg h.1 h'.1), by nlinarith [hx.2]⟩

private theorem Ix_deriv (x y : ℝ) : HasDerivAt (fun z => I z y) (Ix x y) x := by
  have a := (((hasDerivAt_id x).const_sub 1).const_mul tau).mul_const (1-y)
  have H := ((hasDerivAt_id x).mul_const y).mul (a.const_add 1)
  convert H using 1
  · rfl
  · simp only [id_eq]; unfold Ix factor; ring

private theorem I_deriv_right (x y : ℝ) : HasDerivAt (I x) (Ix y x) y := by
  rw [show I x = (fun z => I z x) by funext z; exact I_comm x z]
  exact Ix_deriv y x

private theorem Ixy_deriv (x y : ℝ) : HasDerivAt (Ix x) (Ixy x y) y := by
  have a := (((hasDerivAt_id y).const_sub 1).const_mul tau).mul_const (1-2*x)
  have H := (hasDerivAt_id y).mul (a.const_add 1)
  convert H using 1
  · rfl
  · simp only [id_eq]; unfold Ixy; ring

private theorem factor_lower {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    1-tau*(1-y) ≤ factor x y := by
  have h := mul_nonneg (mul_nonneg tau_bounds.1.le (sub_nonneg.mpr hy.2))
    (sub_nonneg.mpr hx.2)
  unfold factor; nlinarith

private theorem factor_half {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    1/2 ≤ factor x y := by
  have h := factor_lower hx hy
  nlinarith [tau_bounds.2, mul_nonneg tau_bounds.1.le hy.1]

private theorem Ixy_pos {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 < Ixy x y := by
  have h : -1 ≤ (1-2*x)*(1-2*y) := by
    nlinarith [mul_nonneg hx.1 hy.1, mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
  unfold Ixy
  nlinarith [mul_le_mul_of_nonneg_left h tau_bounds.1.le, tau_bounds.2]

private theorem product_factors {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    tau ≤ (1+tau*(1-x)*(1-y))*factor x y*factor y x := by
  have hlo := factor_half hx hy
  have hlo' := factor_half hy hx
  have hpos : 0 ≤ factor x y := by linarith
  have hpos' : 0 ≤ factor y x := by linarith
  have hlead : 1 ≤ 1+tau*(1-x)*(1-y) := by
    linarith [mul_nonneg (mul_nonneg tau_bounds.1.le (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hy.2)]
  suffices H : tau ≤ factor x y * factor y x by
    exact H.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hpos hpos') hlead)
  have high {u v : ℝ} (hu : u ≤ 1/2) (hv : v ≤ 1) : 1 ≤ factor u v := by
    unfold factor
    nlinarith [mul_nonneg (mul_nonneg tau_bounds.1.le (sub_nonneg.mpr hv))
      (show 0 ≤ 1-2*u by linarith)]
  by_cases h : x ≤ 1/2
  · exact tau_bounds.2.le.trans (hlo'.trans (le_mul_of_one_le_left hpos' (high h hy.2)))
  by_cases h' : y ≤ 1/2
  · exact tau_bounds.2.le.trans (hlo.trans (le_mul_of_one_le_right hpos (high h' hx.2)))
  have three {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hv' : 1/2 ≤ v) :
      3/4 ≤ factor u v := by
    have hm := mul_le_mul_of_nonneg_left (show 1-v ≤ 1/2 by linarith) tau_bounds.1.le
    linarith [factor_lower hu hv, tau_bounds.2]
  have H := mul_le_mul (three hx hy (le_of_not_ge h')) (three hy hx (le_of_not_ge h))
    (by norm_num : (0:ℝ)≤3/4) hpos
  linarith [tau_bounds.2]

private theorem derivative_ratio {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    I x y * Ixy x y ≤ (1+I x y) * (Ix x y * Ix y x) := by
  have H := mul_le_mul_of_nonneg_left (product_factors hx hy) (sq_nonneg (x*y))
  unfold I Ixy Ix factor at *
  linarith only [H]

private theorem mixed_nonpos {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    logEntropyCurvature (I x y) * Ix y x * Ix x y + logEntropySlope (I x y)*Ixy x y ≤ 0 := by
  have hi := I_unit hx hy
  have hx' := Ioo_subset_Icc_self hx
  have hy' := Ioo_subset_Icc_self hy
  have fx : 0 ≤ Ix x y := mul_nonneg hy.1.le (by linarith [factor_half hx' hy'])
  have fy : 0 ≤ Ix y x := mul_nonneg hx.1.le (by linarith [factor_half hy' hx'])
  have hh := binEntropy_pos hi.1 hi.2
  by_cases hal : I x y < 1/2
  · have hs : 0 ≤ logEntropySlope (I x y) := div_nonneg (sub_nonneg.mpr
      (log_le_log hi.1 (by linarith))) hh.le
    have H₁ := mul_le_mul_of_nonneg_left (derivative_ratio hx' hy') hs
    have H₂ := mul_le_mul_of_nonneg_right (logEntropy_curvature_bound hi.1 hal) (mul_nonneg fx fy)
    apply le_of_mul_le_mul_left (a := I x y) _ hi.1
    linarith only [H₁,H₂]
  · have hs : logEntropySlope (I x y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (log_le_log (sub_pos.mpr hi.2) (by linarith))) hh.le
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (logEntropyCurvature_neg hi).le fy) fx)
      (mul_nonpos_of_nonpos_of_nonneg hs (Ixy_pos hx' hy').le)

private theorem log_diagonal {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    log (binEntropy (I x x)) + log (binEntropy (I y y)) ≤ 2*log (binEntropy (I x y)) := by
  let F := fun u v => log (binEntropy (I u v))
  let D := fun u v => logEntropySlope (I u v) * Ix u v
  have dx (u v) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => F t v) (D u v) u := by
    have H := (logEntropy_hasDeriv (I_unit hu hv)).comp u (Ix_deriv u v)
    exact H
  have anti (u) (hu : u ∈ Ioo (0:ℝ) 1) : AntitoneOn (D u) (Ioo (0:ℝ) 1) := by
    have h (v) (hv : v ∈ Ioo (0:ℝ) 1) := ((logEntropySlope_hasDeriv (I_unit hu hv)).comp v
      (I_deriv_right u v)).mul (Ixy_deriv u v)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo ..)
      (fun v hv => (h v hv).continuousAt.continuousWithinAt)
      (fun v hv => (h v (interior_subset hv)).hasDerivWithinAt)
    exact fun v hv => mixed_nonpos hu (interior_subset hv)
  have line {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (huv : u ≤ v) :
      F u u + F v v ≤ 2*F u v := by
    have H (t) (ht : t ∈ Ioo (0:ℝ) 1) := (dx t u ht hu).sub (dx t v ht hv)
    have hm : MonotoneOn (fun t => F t u-F t v) (Ioo (0:ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo ..)
        (fun t ht => (H t ht).continuousAt.continuousWithinAt)
        (fun t ht => (H t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => sub_nonneg.mpr (anti t (interior_subset ht) hu hv huv))
    have H' := hm hu hv huv
    have he : F v u = F u v := by dsimp [F]; rw [I_comm]
    dsimp only at H'
    linarith
  rcases le_total x y with h|h
  · exact line hx hy h
  · have H := line hy hx h
    dsimp [F] at H
    rw [I_comm y x] at H
    linarith

theorem phi_zero : phi 0 = 0 := by simp [phi, diagonalInput, baseResponse]
theorem phi_one : phi 1 = 0 := by simp [phi, diagonalInput, baseResponse]

/-- Sadhu–Ursin's pointwise product minorant for the baseline shared sign. -/
theorem baseline_product {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    log 2 * phi x * phi y ≤ binEntropy (jointInput baseResponse x y) := by
  have hI := (baseResponse_admissible hx).joint (baseResponse_admissible hy)
  have hnon := binEntropy_nonneg hI.1 hI.2
  change 0 ≤ binEntropy (jointInput baseResponse x y) at hnon
  rcases hx.1.eq_or_lt with h|hx0
  · subst x; simpa [phi_zero] using hnon
  rcases hx.2.eq_or_lt with h|hx1
  · subst x; simpa [phi_one] using hnon
  rcases hy.1.eq_or_lt with h|hy0
  · subst y; simpa [phi_zero] using hnon
  rcases hy.2.eq_or_lt with h|hy1
  · subst y; simpa [phi_one] using hnon
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx0,hx1⟩
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy0,hy1⟩
  have H := exp_le_exp.mpr (log_diagonal hx' hy')
  rw [exp_add, exp_log (binEntropy_pos (I_unit hx' hx').1 (I_unit hx' hx').2),
    exp_log (binEntropy_pos (I_unit hy' hy').1 (I_unit hy' hy').2),two_mul, exp_add,
    exp_log (binEntropy_pos (I_unit hx' hy').1 (I_unit hx' hy').2)] at H
  have eqn (t) : I t t = diagonalInput t := by rw [← joint_eq_I]; simp [jointInput,diagonalInput,sq]
  rw [eqn,eqn,←joint_eq_I] at H
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  have hφ (t) (ht : t ∈ Icc (0:ℝ) 1) :
      phi t ^ 2 * log 2 = binEntropy (diagonalInput t) := by
    apply (eq_div_iff hlog.ne').mp
    exact sq_sqrt (div_nonneg (binEntropy_nonneg (diagonalInput_unit ht).1 (diagonalInput_unit ht).2) hlog.le)
  rw [←hφ _ hx,←hφ _ hy] at H
  exact le_of_sq_le_sq (by nlinarith only [H]) hnon

end
end Frankl
