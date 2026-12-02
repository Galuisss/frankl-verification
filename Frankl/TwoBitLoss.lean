import Frankl.TwoBitCorrection

/-! The negative- and positive-covariance estimates in the two-bit argument. -/

noncomputable section

namespace Frankl

open Real

theorem concave_quadratic_min {A v x : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hvx : v ≤ x) (hx : 0 < x) :
    min 0 (x - A * x ^ 2) ≤ v - A * v ^ 2 := by
  let lam := v / x
  have hlam0 : 0 ≤ lam := div_nonneg hv hx.le
  have hlam1 : lam ≤ 1 := (div_le_one hx).2 hvx
  let e := x - A * x ^ 2
  let m := min 0 e
  have h0 : m ≤ 0 := min_le_left _ _
  have h1 : m ≤ e := min_le_right _ _
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - lam))
    (mul_le_mul_of_nonneg_left h1 hlam0)
  have hm : m ≤ lam * e := by nlinarith only [hcomb]
  have hrem := mul_nonneg (mul_nonneg hA hv) (sub_nonneg.mpr hvx)
  have heq : v - A * v ^ 2 = lam * e + A * v * (x - v) := by
    dsimp [lam, e]
    field_simp
    ring
  change m ≤ _
  rw [heq]
  linarith

theorem negative_covariance_correction {x K δ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1/4)
    (hK : 0 < K) (hδ : δ ≤ 0) (hlo : -x ≤ δ) :
    (-1/32 : ℝ) ≤ -δ + (8 - 2 / x) * δ ^ 2 - δ ^ 3 / K ∧
      (1/8 ≤ x → 0 ≤ -δ + (8 - 2 / x) * δ ^ 2 - δ ^ 3 / K) := by
  let v := -δ
  let A := 2 / x - 8
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hvx : v ≤ x := by dsimp [v]; linarith
  have hA : 0 ≤ A := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hx).2
    linarith
  have hm := concave_quadratic_min hA hv hvx hx
  have heq : x - A * x ^ 2 = 8 * x ^ 2 - x := by
    dsimp [A]
    field_simp
    ring
  have hend : (-1/32 : ℝ) ≤ x - A * x ^ 2 := by
    rw [heq]
    nlinarith only [sq_nonneg (x - 1/16)]
  have hmin : (-1/32 : ℝ) ≤ min 0 (x - A * x ^ 2) := le_min (by norm_num) hend
  have hcubic : 0 ≤ v ^ 3 / K := div_nonneg (pow_nonneg hv _) hK.le
  have hcorr : -δ + (8 - 2 / x) * δ ^ 2 - δ ^ 3 / K = v - A * v ^ 2 + v ^ 3 / K := by
    dsimp [v, A]
    ring
  rw [hcorr]
  constructor
  · exact (hmin.trans hm).trans (le_add_of_nonneg_right hcubic)
  · intro hxe
    have he0 : 0 ≤ x - A * x ^ 2 := by
      rw [heq]
      have hmul := mul_nonneg hx.le (show 0 ≤ 8 * x - 1 by linarith)
      nlinarith only [hmul]
    rw [min_eq_left he0] at hm
    exact hm.trans (le_add_of_nonneg_right hcubic)

theorem positive_covariance_correction {x K δ : ℝ} (hx : 1/12 ≤ x) (hK : 1/36 ≤ K)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/80) :
    -(5/4 : ℝ) * δ ≤ -δ + (8 - 2 / x) * δ ^ 2 - δ ^ 3 / K := by
  have hx0 : 0 < x := by linarith
  have hK0 : 0 < K := by linarith
  have hcoef : 2 / x - 8 ≤ (16 : ℝ) := by
    have h := (div_le_iff₀ hx0).2 (show (2 : ℝ) ≤ 24 * x by linarith)
    linarith
  have hInvK : 1 / K ≤ (36 : ℝ) := (div_le_iff₀ hK0).2 (by linarith)
  have hcoefterm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg δ)
  have hcubic : δ ^ 3 / K ≤ 36 * δ ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hInvK (pow_nonneg hδ 3)
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
  have h2 : δ ^ 2 ≤ δ / 80 := by
    have h := mul_nonneg hδ (sub_nonneg.mpr hδmax)
    nlinarith only [h]
  have h3 : δ ^ 3 ≤ δ / 6400 := by
    have hs := pow_le_pow_left₀ hδ hδmax 2
    have hm := mul_le_mul_of_nonneg_left hs hδ
    nlinarith only [hm]
  nlinarith only [hcoefterm, hcubic, h2, h3, hδ]

/-- The two-bit gain loses at most (4/5)(p−cStar) from twice the one-bit gain. -/
theorem twoBitGain_ge_two_dOne_sub {p t δ : ℝ}
    (hpc : cStar ≤ p) (hp : p ≤ 2/5) (htc : cStar * (1 - p) ≤ t) (htp : t ≤ p)
    (hδcond : δ ≤ (1 - p) * (t - cStar)) (hP : ∀ z, 0 < twoBitCell p t δ z) :
    2 * dOne p - (4/5 : ℝ) * (p - cStar) ≤ twoBitGain p t δ := by
  have hc := twoBit_constant_bounds.1
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have htRange : t ∈ Set.Icc (1/5 : ℝ) (2/5) := by
    have hprod := mul_le_mul (show (19/50 : ℝ) ≤ cStar by linarith)
      (show (3/5 : ℝ) ≤ 1 - p by linarith) (by norm_num : (0 : ℝ) ≤ 3/5)
      (by linarith : 0 ≤ cStar)
    constructor <;> nlinarith
  have hpRange : p ∈ Set.Icc (1/5 : ℝ) (2/5) := ⟨by linarith, hp⟩
  have ht0 : 0 < t := by linarith [htRange.1]
  have ht1 : t < 1 := by linarith [htRange.2]
  have hmono := dOne_antitone htRange hpRange htp
  have hx : 0 < p * t := mul_pos hp0 ht0
  have hxmax : p * t ≤ 1/4 := by
    have hmul := mul_le_mul hp htRange.2 ht0.le (by norm_num : (0 : ℝ) ≤ 2/5)
    nlinarith only [hmul]
  have hK := twoBitK_pos hp0 hp1 ht0 ht1
  have hlo : -(p * t) ≤ δ := by
    have h := hP (true, true)
    dsimp [twoBitCell] at h
    linarith
  have hgain := twoBitGain_lower hp0 hp1 ht0 ht1 hP
  by_cases hδ : δ ≤ 0
  · have hneg := negative_covariance_correction hx hxmax hK hδ hlo
    by_cases hxe : 1/8 ≤ p * t
    · have hcor := hneg.2 hxe
      nlinarith only [hgain, hmono, hcor, hpc]
    · have hpt : p * t < 1/8 := lt_of_not_ge hxe
      have htThird : t < 1/3 := by
        by_contra h
        have hmul := mul_le_mul (show (19/50 : ℝ) ≤ p by linarith)
          (show (1/3 : ℝ) ≤ t from le_of_not_gt h) (by norm_num : (0 : ℝ) ≤ 1/3) hp0.le
        nlinarith only [hmul, hpt]
      have hdT := dOne_antitone htRange (by norm_num : (1/3 : ℝ) ∈ Set.Icc (1/5 : ℝ) (2/5)) htThird.le
      have hdP := dOne_antitone (by norm_num : (19/50 : ℝ) ∈ Set.Icc (1/5 : ℝ) (2/5)) hpRange
        (show (19/50 : ℝ) ≤ p by linarith)
      nlinarith only [hgain, hneg.1, hdT, hdP, dOne_gap, hpc]
  · have hδ0 : 0 < δ := lt_of_not_ge hδ
    have htStar : cStar < t := by
      by_contra h
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos h1p.le
        (sub_nonpos.mpr (le_of_not_gt h))
      linarith
    have hsmallx : (1/12 : ℝ) ≤ p * t := by
      have hmul := mul_le_mul (show (19/50 : ℝ) ≤ p by linarith)
        (show (19/50 : ℝ) ≤ t by linarith) (by norm_num : (0 : ℝ) ≤ 19/50) hp0.le
      nlinarith only [hmul]
    have hpFac : (1/5 : ℝ) ≤ p * (1 - p) := by
      have hmul := mul_le_mul (show (1/3 : ℝ) ≤ p by linarith)
        (show (3/5 : ℝ) ≤ 1 - p by linarith) (by norm_num : (0 : ℝ) ≤ 3/5) hp0.le
      nlinarith only [hmul]
    have htFac : (1/5 : ℝ) ≤ t * (1 - t) := by
      have hmul := mul_le_mul (show (1/3 : ℝ) ≤ t by linarith)
        (show (3/5 : ℝ) ≤ 1 - t by linarith [htRange.2]) (by norm_num : (0 : ℝ) ≤ 3/5) ht0.le
      nlinarith only [hmul]
    have hsmallK : (1/36 : ℝ) ≤ twoBitK p t := by
      have hmul := mul_le_mul hpFac htFac (by norm_num : (0 : ℝ) ≤ 1/5)
        (mul_nonneg hp0.le h1p.le)
      unfold twoBitK
      nlinarith only [hmul]
    have hpc0 : 0 ≤ p - cStar := sub_nonneg.mpr hpc
    have hδp : δ ≤ (1 - p) * (p - cStar) :=
      hδcond.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right htp _) h1p.le)
    have hδmax : δ ≤ 1/80 := by
      have hmul := mul_le_mul (show 1 - p ≤ (31/50 : ℝ) by linarith)
        (show p - cStar ≤ (1/50 : ℝ) by linarith) hpc0 (by norm_num : (0 : ℝ) ≤ 31/50)
      nlinarith only [hδp, hmul]
    have hcor := positive_covariance_correction hsmallx hsmallK hδ0.le hδmax
    have hloss : (5/4 : ℝ) * δ ≤ (4/5 : ℝ) * (p - cStar) := by
      have hmul := mul_le_mul_of_nonneg_left hδp (by norm_num : (0 : ℝ) ≤ 5/4)
      have hconst : (5/4 : ℝ) * (1 - p) ≤ 4/5 := by linarith
      have hmul' := mul_le_mul_of_nonneg_right hconst hpc0
      nlinarith only [hmul, hmul']
    nlinarith only [hgain, hmono, hcor, hloss]

/-- Combine the two-bit gain with the fixed-trace inequality. -/
theorem twoBit_fixed_bound {p t δ L H : ℝ}
    (hpc : cStar ≤ p) (hp : p ≤ 2/5) (htc : cStar * (1 - p) ≤ t) (htp : t ≤ p)
    (hδcond : δ ≤ (1 - p) * (t - cStar)) (hP : ∀ z, 0 < twoBitCell p t δ z)
    (hH : (4/5 : ℝ) * baselineMean ≤ H)
    (hfixed : baselineMean * twoBitGain p t δ ≤ (p - cStar) * (L - H)) :
    2 * baselineMean * dOne p ≤ (p - cStar) * L := by
  have hgain := twoBitGain_ge_two_dOne_sub hpc hp htc htp hδcond hP
  have hm0 := twoBit_constant_bounds.2.2.1
  have hmul := mul_le_mul_of_nonneg_left hgain hm0.le
  have hcomp := mul_nonneg (sub_nonneg.mpr hpc) (sub_nonneg.mpr hH)
  nlinarith only [hfixed, hmul, hcomp]

end Frankl
