import Frankl.ArcKernel

namespace Frankl
open Real Set
noncomputable section

theorem binEntropy_quadratic_loss {t : ℝ} (ht : 0 < t) (hhalf : t ≤ 1/2) :
    log 2-binEntropy t ≤ (1/2-t)^2 / (2*t*(1-t)) := by
  let d := t*(1-t)
  have ht' : t<1 := by linarith
  have hd : 0 < d := mul_pos ht (sub_pos.mpr ht')
  let F := fun s => binEntropy s+(s-1/2)^2/(2*d)
  let D := fun s => logSlope s+(s-1/2)/d
  have hD (s) (hs : s ∈ Icc t (1/2:ℝ)) :
      HasDerivAt D (-1/(s*(1-s))+1/d) s := by
    have h0 := ht.trans_le hs.1
    have h1 : 0 < 1-s := by linarith [hs.2]
    have H := ((((hasDerivAt_id s).const_sub 1).log h1.ne').sub (hasDerivAt_log h0.ne')).add
      (((hasDerivAt_id s).sub_const (1/2)).div_const d)
    convert H using 1
    · rfl
    · simp only [id_eq]; field_simp [h0.ne',h1.ne']; ring
  have hF (s) (hs : s ∈ Icc t (1/2:ℝ)) : HasDerivAt F (D s) s := by
    have H := (hasDerivAt_binEntropy (ht.trans_le hs.1).ne' (by linarith [hs.2])).add
      ((((hasDerivAt_id s).sub_const (1/2)).pow 2).div_const (2*d))
    convert H using 1
    · rfl
    · simp only [id_eq]; unfold D logSlope; field_simp; ring
  have Hm : MonotoneOn D (Icc t (1/2:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun s hs => (hD _ hs).continuousAt.continuousWithinAt)
      (fun s hs => (hD _ (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    have hs' : s ∈ Icc t (1/2:ℝ) := interior_subset hs
    have hb : d ≤ s*(1-s) := by
      dsimp [d]; nlinarith [mul_nonneg (sub_nonneg.mpr hs'.1) (show 0 ≤ 1-t-s by linarith [hs'.2])]
    have h := one_div_le_one_div_of_le hd hb
    rw [neg_div]; linarith only [h]
  have hmid : D (1/2) = 0 := by norm_num [D,logSlope]
  have Ha : AntitoneOn F (Icc t (1/2:ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun s hs => (hF _ hs).continuousAt.continuousWithinAt)
      (fun s hs => (hF _ (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    have hs' : s ∈ Icc t (1/2:ℝ) := interior_subset hs
    exact (Hm hs' (right_mem_Icc.mpr hhalf) hs'.2).trans_eq hmid
  have H := Ha (left_mem_Icc.mpr hhalf) (right_mem_Icc.mpr hhalf) hhalf
  dsimp [F,d] at H
  rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,binEntropy_two_inv] at H
  norm_num at H
  have he : (1/2-t)^2/(2*t*(1-t))=(t-(2:ℝ)⁻¹)^2/(2*(t*(1-t))) := by ring
  rw [he]
  linarith

private theorem arc_member {x : ℝ} (hx : x ∈ arcBand) :
    0 < x ∧ x^2 < 1/2 ∧ 0 < circleResponse x := by
  have hx₁ := hx.1; have hx₂ := hx.2
  change 57/100 ≤ x at hx₁
  change x ≤ 139/200 at hx₂
  have h0 : 0 < x := by linarith
  have hs := pow_le_pow_left₀ h0.le hx₂ 2
  have h : x^2 < 1/2 := by linarith
  exact ⟨h0,h,sqrt_pos.mpr (sub_pos.mpr h)⟩

theorem circle_identity {x y : ℝ} (hx : x ∈ arcBand) (hy : y ∈ arcBand) :
    (1/2-jointInput circleResponse x y) =
      (x-y)^2/2*(1+(x+y)^2/(circleResponse x+circleResponse y)^2) := by
  obtain ⟨_,hx',hfx⟩ := arc_member hx
  obtain ⟨_,hy',hfy⟩ := arc_member hy
  have xx : circleResponse x ^2 = 1/2-x^2 := sq_sqrt (sub_nonneg.mpr hx'.le)
  have yy : circleResponse y ^2 = 1/2-y^2 := sq_sqrt (sub_nonneg.mpr hy'.le)
  have hp := add_pos hfx hfy
  have hnorm : 1/2-jointInput circleResponse x y =
      ((x-y)^2+(circleResponse x-circleResponse y)^2)/2 := by unfold jointInput; nlinarith
  have hf : (circleResponse x-circleResponse y) = -(x-y)*(x+y)/(circleResponse x+circleResponse y) := by
    apply (eq_div_iff hp.ne').mpr; nlinarith
  rw [hnorm,hf]
  field_simp

def arcRatio (x y : ℝ) :=
  let i := jointInput circleResponse x y
  gainWeight*(x-y)^2/(4*i*(1-i))*(1+(x+y)^2/(circleResponse x+circleResponse y)^2)^2

/-- The finite secant-energy check on J² yields the arithmetic-mean arc minorant. -/
theorem arc_square_of_ratio {x y : ℝ} (hx : x ∈ arcBand) (hy : y ∈ arcBand)
    (hc : arcRatio x y ≤ arcEnergyFloor x y) :
    (amplitude x^2+amplitude y^2)/2 ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y := by
  let i := jointInput circleResponse x y
  let c := (1+(x+y)^2/(circleResponse x+circleResponse y)^2)
  have hI := circle_identity hx hy
  change 1/2-i=(x-y)^2/2*c at hI
  have hc0 : 0 ≤ c := by unfold c; positivity
  obtain ⟨hx₀,_,hx₁⟩ := arc_member hx
  obtain ⟨hy₀,_,hy₁⟩ := arc_member hy
  have hi : 0 < i := add_pos (mul_pos hx₀ hy₀) (mul_pos hx₁ hy₁)
  have hhi : i ≤ 1/2 := by nlinarith [mul_nonneg (sq_nonneg (x-y)) hc0]
  have ht := binEntropy_quadratic_loss hi hhi
  rw [hI] at ht
  have hq := gainWeight_pos.trans' (by norm_num : (0:ℝ)≤23/100)
  have hE := arc_energy_lower hx hy
  have heq : 2*gainWeight*(((x-y)^2/2*c)^2/(2*i*(1-i))) = (x-y)^2*arcRatio x y := by
    change _ = (x-y)^2*(gainWeight*(x-y)^2/(4*i*(1-i))*c^2)
    field_simp; ring
  have hfin := le_trans (mul_le_mul_of_nonneg_left hc (sq_nonneg (x-y))) hE
  have hpoly := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*gainWeight by linarith)
  rw [heq] at hpoly
  have amp (z) (hz : z ∈ arcBand) : amplitude z ^2 = baselineQ-deficit z z := by
    have hu : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    rw [amplitude,if_pos hz,sq_sqrt]
    apply sub_nonneg.mpr
    exact (baseline_diagonal hu).trans (mul_le_mul_of_nonneg_left binEntropy_le_log_two hq)
  rw [amp x hx,amp y hy]
  have hrep : jointInput arcResponse x y = i := by simp [i,jointInput,arcResponse,hx,hy]
  rw [hrep,show baselineQ=gainWeight*log 2 from rfl]
  linarith

end
end Frankl
