import Frankl.BaseKernel
import Frankl.ResidualCheck
import Frankl.CertificateLog

namespace Frankl
open Real Set Numerics
noncomputable section

theorem entropy_log_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    -x*log x ≤ binEntropy x ∧ binEntropy x ≤ x*(1-log x) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hL := negMulLog_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  have hU := negMulLog_le_one_sub_self (sub_nonneg.mpr hx.2)
  unfold negMulLog at *
  constructor <;> linarith

theorem logSlope_antitone : AntitoneOn logSlope (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  unfold logSlope
  exact sub_le_sub (log_le_log (sub_pos.mpr hy.2) (sub_le_sub_left hxy 1))
    (log_le_log hx.1 hxy)

theorem entropy_increment {u v : ℝ} (hu : 0 < u) (hv : v < 1) (huv : u ≤ v) :
    (v-u)*logSlope v ≤ binEntropy v - binEntropy u ∧
    binEntropy v - binEntropy u ≤ (v-u)*logSlope u := by
  obtain ⟨t,ht,he⟩ := centered_formula (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    (fun z hz => hasDerivAt_binEntropy (hu.trans_le hz.1).ne' (hz.2.trans_lt hv).ne)
  change binEntropy v = binEntropy u+(v-u)*logSlope t at he
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu,huv.trans_lt hv⟩
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hu.trans_le huv,hv⟩
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hu.trans_le ht.1,ht.2.trans_lt hv⟩
  constructor <;> nlinarith only [he,mul_le_mul_of_nonneg_left (logSlope_antitone ht' hv' ht.2)
    (sub_nonneg.mpr huv),mul_le_mul_of_nonneg_left (logSlope_antitone hu' ht' ht.1) (sub_nonneg.mpr huv)]

private theorem region_constants :
    0.43 < binEntropy 0.16 ∧ logSlope 0.16 < 1.66 := by
  have hh := Box.mem_entPoint (q := 4/25) (by norm_num) (by norm_num)
  have chk : (43/100:ℚ) < (Box.entPoint (4/25)).lo := by decide +kernel
  have hl := ((Rat.cast_lt (K := ℝ)).mpr chk).trans_le hh.1
  have hs := mem_fastLog (q := 21/4) (by norm_num) 3
  have hlog := hs.2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr
    (show (fastLog (21/4)).hi < 166/100 by decide +kernel))
  norm_num at hl hlog
  constructor
  · rw [show (0.16:ℝ)=4/25 by norm_num,show (0.43:ℝ)=43/100 by norm_num]; exact hl
  · unfold logSlope
    rw [← log_div (by norm_num) (by norm_num),show (1-0.16)/0.16=(21/4:ℝ) by norm_num]
    convert hlog using 1 <;> norm_num

theorem calibration_band {x : ℝ} (hx : x ∈ Icc (0.4:ℝ) 0.67) :
    baseResponse x ≤ calibratedResponse x ∧
      (0.16 ≤ diagonalInput x ∧ diagonalInput x ≤ jointInput calibratedResponse x x ∧
        jointInput calibratedResponse x x ≤ 1/2) := by
  have hunit : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hr := contactRoot_mem
  norm_num [contactHi,contactLo] at hr
  have hh := diagonalInput_mono hunit (show contactRoot ∈ Icc (0:ℝ) 1 from
    ⟨by linarith [hr.1],by linarith [hr.2]⟩) (by linarith [hr.1,hx.2])
  rw [diagonalInput_root] at hh
  have hi : 0.16 ≤ diagonalInput x := by
    unfold diagonalInput
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.4) hx.1 2,sq_nonneg (baseResponse x)]
  have hb := baseResponse_admissible hunit
  by_cases h : x ≤ 1/2
  · have eqn : calibratedResponse x = x := if_pos ⟨by linarith [hx.1],h⟩
    have hs := pow_le_pow_left₀ hunit.1 h 2
    unfold jointInput
    rw [eqn]
    refine ⟨hb.2.1,hi,?_,by nlinarith⟩
    unfold diagonalInput
    nlinarith [pow_le_pow_left₀ hb.1 hb.2.1 2]
  · have eqn : calibratedResponse x = circleResponse x := by
      simp only [calibratedResponse, h, and_false, if_false, lt_of_not_ge h, true_and]
      exact if_pos (by linarith [hx.2])
    have he : jointInput calibratedResponse x x = 1/2 := by
      unfold jointInput; rw [eqn]
      exact circle_diag (le_of_not_ge h) (by linarith [hx.2])
    rw [he,eqn]
    refine ⟨?_,hi,hh,le_rfl⟩
    apply (le_sqrt hb.1 (show 0 ≤ 1/2-x^2 by dsimp [diagonalInput] at hh; nlinarith [sq_nonneg (baseResponse x)])).mpr
    dsimp [diagonalInput] at hh; linarith

/-- Lipschitz bound on the diagonal calibration improvement. -/
theorem improvement_le_response_change {x : ℝ} (hx : x ∈ Icc (0.4:ℝ) 0.67) :
    improvement x ≤ 0.90*(calibratedResponse x-baseResponse x) := by
  obtain ⟨hresp,hu₀,hu₁,hv⟩ := calibration_band hx
  let u := diagonalInput x
  let v := jointInput calibratedResponse x x
  have hxU : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hs := baseResponse_admissible hxU
  have hc := calibrated_admissible x hxU
  have hc' : calibratedResponse x ≤ 1/2 := by
    have h1 := hc.2.trans (min_le_left ..)
    have h2 := hc.2.trans (min_le_right ..)
    linarith
  have hdiff : v-u = (calibratedResponse x-baseResponse x)*(calibratedResponse x+baseResponse x) := by
    dsimp [u,v,jointInput,diagonalInput]; ring
  have eu := entropy_increment (u := u) (v := v) (by linarith : 0<u) (by linarith : v<1) hu₁
  have slope := logSlope_antitone (show (0.16:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
    (show u ∈ Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩) hu₀
  have hcost : binEntropy v-binEntropy u ≤ 1.66*(calibratedResponse x-baseResponse x) := by
    have H₁ := mul_le_mul_of_nonneg_left (slope.trans region_constants.2.le) (sub_nonneg.mpr hu₁)
    have H₂ := mul_le_mul_of_nonneg_left (show calibratedResponse x+baseResponse x ≤ 1 by linarith)
      (sub_nonneg.mpr hresp)
    nlinarith [eu.2]
  have hmin := binEntropy_strictMonoOn.monotoneOn (show (0.16:ℝ) ∈ Icc 0 2⁻¹ by constructor <;> norm_num)
    (show u ∈ Icc (0:ℝ) 2⁻¹ from ⟨by linarith,by linarith⟩) hu₀
  have hinc := binEntropy_strictMonoOn.monotoneOn (show u ∈ Icc (0:ℝ) 2⁻¹ from ⟨by linarith,by linarith⟩)
    (show v ∈ Icc (0:ℝ) 2⁻¹ from ⟨by linarith,by linarith⟩) hu₁
  let A := sqrt (binEntropy u/log 2)
  let B := sqrt (binEntropy v/log 2)
  have hL := log_two_gt_d9
  have hU := log_two_lt_d9
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have sqA : A^2*log 2 = binEntropy u := (eq_div_iff hl.ne').mp (sq_sqrt (by
    apply div_nonneg _ hl.le; linarith [region_constants.1]))
  have sqB : B^2*log 2 = binEntropy v := (eq_div_iff hl.ne').mp (sq_sqrt (by
    apply div_nonneg _ hl.le; linarith [region_constants.1]))
  have hA : 0.78 ≤ A := by
    apply (le_sqrt (by norm_num) (by apply div_nonneg _ hl.le; linarith [region_constants.1])).mpr
    apply (le_div_iff₀ hl).mpr
    linarith [region_constants.1]
  have hAB : A ≤ B := sqrt_le_sqrt ((div_le_div_iff_of_pos_right hl).mpr hinc)
  have hprod : 1.08 ≤ (B+A)*log 2 := by
    nlinarith [mul_nonneg (show 0 ≤ B+A-1.56 by linarith) hl.le]
  have hΔ := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hAB)
  change 58/100*(B-A) ≤ _
  nlinarith [hΔ]

end
end Frankl
