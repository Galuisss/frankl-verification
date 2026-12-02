import Frankl.SmallStrip
import Frankl.FeatureBoxes

namespace Frankl
open Real Set
noncomputable section

theorem amplitude_nonnegative (x : ℝ) : 0 ≤ amplitude x := by
  unfold amplitude; split <;> exact sqrt_nonneg _

theorem phi_mul_residualFeature {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    phi x*residualFeature x = baselineQ*(phi x)^2-deficit x x := by
  unfold residualFeature
  by_cases he : phi x=0
  · have h := baseline_diagonal hx
    rw [←phi_sq_eq hx,he] at h
    have hd := deficit_diag_nonneg hx
    simp [he] at h ⊢
    linarith
  · field_simp

theorem amplitude_sq_outside {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hJ : x ∉ arcBand) :
    amplitude x ^2 = baselineQ*((phi x)^2+2*phi x*improvement x)-deficit x x := by
  have hQ := baseline_constant_bounds.2.2.1.trans' (by norm_num : (0:ℝ)≤16235550371205011/10^17)
  rw [amplitude,if_neg hJ,sq_sqrt]
  · nlinarith only [phi_mul_residualFeature hx]
  · apply mul_nonneg (phi_unit hx).1
    exact add_nonneg (residualFeature_bounds hx).1 (mul_nonneg (by linarith) (improvement_nonneg hx))

theorem arc_outside {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxJ : x ∉ arcBand) (hyJ : y ∉ arcBand) (hcal : Numerics.CalibratedAt x y) :
    amplitude x*amplitude y ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y := by
  have hQ0 : 0 ≤ baselineQ := by linarith [baseline_constant_bounds.2.2.1]
  have hq0 : 0 ≤ gainWeight := by linarith [gainWeight_pos]
  let S := phi x*phi y+phi x*improvement y+improvement x*phi y
  have hS : 0 ≤ S := by
    dsimp [S]; have := (phi_unit hx).1; have := (phi_unit hy).1; have := improvement_nonneg hx
    have := improvement_nonneg hy; positivity
  have hcal' := mul_le_mul_of_nonneg_left hcal hq0
  have hj : jointInput arcResponse x y = jointInput calibratedResponse x y := by
    simp [jointInput,arcResponse,hxJ,hyJ]
  change gainWeight*(log 2*S) ≤ _ at hcal'
  rw [hj]
  have hQ : baselineQ = gainWeight*log 2 := rfl
  let a := sqrt (deficit x x)
  let b := sqrt (deficit y y)
  let u := amplitude x
  let v := amplitude y
  have hA : a^2+u^2 = baselineQ*((phi x)^2+2*phi x*improvement x) := by
    dsimp [a,u]; rw [sq_sqrt (deficit_diag_nonneg hx),amplitude_sq_outside hx hxJ];ring
  have hB : b^2+v^2 = baselineQ*((phi y)^2+2*phi y*improvement y) := by
    dsimp [b,v]; rw [sq_sqrt (deficit_diag_nonneg hy),amplitude_sq_outside hy hyJ];ring
  have cs : (a*b+u*v)^2 ≤ (a^2+u^2)*(b^2+v^2) := by nlinarith [sq_nonneg (a*v-b*u)]
  rw [hA,hB] at cs
  have hh : a*b+u*v ≤ baselineQ*S := by
    apply le_of_sq_le_sq _ (mul_nonneg hQ0 hS)
    apply cs.trans
    dsimp [S]
    nlinarith [mul_nonneg (sq_nonneg baselineQ) (sq_nonneg (phi x*improvement y-phi y*improvement x))]
  have hd : deficit x y ≤ a*b := deficit_cauchy hx hy
  change u*v ≤ _
  rw [hQ] at hh
  linarith

theorem arc_endpoint_strip {x y : ℝ} (hx : x ∈ arcBand) (hy : y ∈ Icc (0:ℝ) (1/4096))
    (hBx : amplitude x ≤ 13/100) :
    amplitude x*amplitude y ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y := by
  have hxU : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyU : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have hyJ : y ∉ arcBand := by intro h; linarith [h.1,hy.2]
  have hyg : improvement y = 0 := by
    have eqn : calibratedResponse y = baseResponse y := by
      unfold calibratedResponse
      rw [if_neg (show ¬(2/5≤y ∧ y≤1/2) by rintro ⟨h,_⟩; linarith [hy.2]),
        if_neg (show ¬(1/2<y ∧ y≤67/100) by rintro ⟨h,_⟩; linarith [hy.2])]
    simp [improvement,jointInput,eqn,phi,diagonalInput,sq]
  have hq : 0 ≤ gainWeight := by linarith [gainWeight_pos]
  have hq' : gainWeight ≤ 0.24 := by unfold gainWeight; linarith [baseline_constant_bounds.2.1]
  have ha := amplitude_sq_outside hyU hyJ
  rw [hyg, mul_zero, add_zero,show baselineQ=gainWeight*log 2 from rfl] at ha
  have hquad : amplitude y ^2 ≤ gainWeight*binEntropy (diagonalInput y) := by
    rw [←phi_sq_eq hyU]
    nlinarith [deficit_diag_nonneg hyU]
  rcases hy.1.eq_or_lt with he|hy0
  · subst y
    simp [diagonalInput,baseResponse] at hquad
    have hA : amplitude 0=0 := by nlinarith [sq_nonneg (amplitude 0)]
    have hz : arcResponse 0 = 0 := by norm_num [arcResponse,arcBand,calibratedResponse,baseResponse]
    simp [hA,hz,deficit,jointInput]
  have hx0 : 0 < x := by linarith [hx.1]
  let i := jointInput arcResponse x y
  let z := -log y
  have hI := joint_le_right arc_admissible hxU hyU
  have hi : 0 < i := (mul_pos hx0 hy0).trans_le hI.1
  have hz : 8.3 ≤ z := by
    have H := log_le_log hy0 hy.2
    rw [show (1/4096:ℝ)=(2:ℝ)^(-12:ℤ) by norm_num,log_zpow] at H
    dsimp [z]; push_cast at H; linarith [log_two_gt_d9]
  have hlog : z ≤ -log i := neg_le_neg (log_le_log hi hI.2)
  have hh := (entropy_log_bounds (x:=i) ⟨hi.le,hI.2.trans hyU.2⟩).1
  have hl : x*y*z ≤ binEntropy i := by
    have h := mul_le_mul hI.1 hlog (by linarith : 0 ≤ z) hi.le
    nlinarith
  have hk := deficit_le_product hxU hyU
  have hL : x*y*(gainWeight*z-1) ≤ gainWeight*binEntropy i-deficit x y := by
    nlinarith [mul_le_mul_of_nonneg_left hl hq]
  have he := entropy_diagonal_small (y:=y) ⟨hy0,by linarith [hy.2]⟩
  rw [show 1-2*log y=1+2*z by dsimp [z];ring] at he
  have hB : (amplitude y)^2 ≤ 0.36*y^2*(1+2*z) := by
    nlinarith [mul_le_mul he hq' hq (by positivity)]
  have hX : 0.57 ≤ x := by linarith [hx.1]
  have hG : 0.23*z ≤ gainWeight*z := mul_le_mul_of_nonneg_right (show 0.23≤gainWeight by linarith [gainWeight_pos]) (by linarith)
  have hpos : 0 ≤ 0.23*z-1 := by linarith
  have hpoly : (0.13:ℝ)^2*(0.36*(1+2*z)) ≤ (0.57*(0.23*z-1))^2 := by
    nlinarith [sq_nonneg (z-8.3),hz]
  have hBy : 0.13*amplitude y ≤ 0.57*y*(0.23*z-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hB,mul_le_mul_of_nonneg_right hpoly (sq_nonneg y)]
  apply (mul_le_mul_of_nonneg_right hBx (amplitude_nonnegative y)).trans
  rw [show (13/100:ℝ)=0.13 by norm_num]
  apply hBy.trans
  apply le_trans _ hL
  have H := mul_le_mul hX (sub_le_sub_right hG 1) hpos hxU.1
  nlinarith only [mul_le_mul_of_nonneg_right H hy0.le]

end
end Frankl
