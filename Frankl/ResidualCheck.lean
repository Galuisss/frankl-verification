import Frankl.IntervalFunctions
import Frankl.EntropyEnclosure

namespace Frankl.Numerics
open Real Set LeanCert.Core Certificate Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

theorem centered_formula {f f' : ℝ → ℝ} {a b c x : ℝ} (hc : c ∈ Icc a b)
    (hx : x ∈ Icc a b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    ∃ t ∈ Icc a b, f x = f c+(x-c)*f' t := by
  have H {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hlt : u < v) :
      ∃ t ∈ Icc a b, f v - f u = (v-u)*f' t := by
    have sub := Icc_subset_Icc hu.1 hv.2
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hlt
      (fun t ht => (hf _ (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf _ (sub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
    have hmem := sub (Ioo_subset_Icc_self ht)
    rw [(hf _ hmem).deriv] at he
    exact ⟨t,hmem,by nlinarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he]⟩
  rcases lt_trichotomy c x with h|h|h
  · obtain ⟨t,ht,he⟩ := H hc hx h
    exact ⟨t,ht,by linarith⟩
  · exact ⟨c,hc,by simp [h]⟩
  · obtain ⟨t,ht,he⟩ := H hx hc h
    exact ⟨t,ht,by linarith⟩

def valueBox (X U : Box) : Box := qBox ⊠ U.entropy ⊟ deficitBox X
def derivativeBox (X U : Box) : Box :=
  qBox ⊠ slopeBox U ⊠ diagDerivBox X ⊞ point 2 ⊠ contactBox X

def curvatureBox (X U : Box) : Box :=
  let D := diagDerivBox X
  qBox ⊠ (slopeBox U ⊠ diagSecondBox X ⊟ (D ⊠ D) ⊠ (U ⊠ (point 1 ⊟ U)).inverse) ⊞
    point 2 ⊠ ((point 1 ⊞ X).logarithm ⊟ (point 1 ⊟ X).logarithm ⊟ point 1 ⊞ X ⊠ (point 1 ⊞ X).inverse)

theorem valueBox_sound {X U : Box} {x : ℝ} (hx : X.Holds x) (hu : U.Holds (diagonalInput x))
    (h : x ∈ Icc (0:ℝ) 1) : (valueBox X U).Holds (residualNumerator x) :=
  (qBox_sound.times (hu.entropy (diagonalInput_unit h))).minus (deficitBox_sound hx h)

theorem derivativeBox_sound {X U : Box} {x : ℝ} (hx : X.Holds x) (hu : U.Holds (diagonalInput x)) :
    (derivativeBox X U).Holds (residualDerivative x) := by
  simpa only [derivativeBox,residualDerivative,Rat.cast_ofNat] using
    ((qBox_sound.times (slopeBox_sound hu)).times (diagDerivBox_sound hx)).plus
      ((holds_point 2).times (contactBox_sound hx))

theorem curvatureBox_sound {X U : Box} {x : ℝ} (hx : X.Holds x) (hu : U.Holds (diagonalInput x)) :
    (curvatureBox X U).Holds (residualSecond x) := by
  have hD := diagDerivBox_sound hx
  have h1 := (holds_point 1).plus hx
  have hm := (holds_point 1).minus hx
  simpa only [curvatureBox,residualSecond,Rat.cast_ofNat,Rat.cast_one,sq,div_eq_mul_inv] using
    (qBox_sound.times (((slopeBox_sound hu).times (diagSecondBox_sound hx)).minus
      ((hD.times hD).times (hu.times ((holds_point 1).minus hu)).inverse))).plus
       ((holds_point 2).times (((h1.logarithm.minus hm.logarithm).minus
         (holds_point 1)).plus (hx.times h1.inverse)))

def centeredResidual (a b : ℚ) : Box :=
  let c := (a+b)/2
  let X := endpoints a b
  valueBox (point c) (diagBox (point c)) ⊞ (X ⊟ point c) ⊠ derivativeBox X (diagRange a b)

theorem centeredResidual_sound {a b : ℚ} {x : ℝ} (ha : 0 < a) (hb : b < 1) (hx : Encloses a b x) :
    (centeredResidual a b).Holds (residualNumerator x) := by
  let c := (a+b)/2
  have hha : (0:ℝ) < a := by exact_mod_cast ha
  have hhb : (b:ℝ) < 1 := by exact_mod_cast hb
  have hc : (c:ℝ) ∈ Icc (a:ℝ) b := by
    dsimp [c]; push_cast; constructor <;> linarith [hx.1,hx.2]
  have hc' : (c:ℝ) ∈ Icc (0:ℝ) 1 := ⟨hha.le.trans hc.1,hc.2.trans hhb.le⟩
  obtain ⟨t,ht,he⟩ := centered_formula hc hx fun v hv =>
    residual_hasDeriv ⟨hha.trans_le hv.1,hv.2.trans_lt hhb⟩
  rw [he]
  exact (valueBox_sound (holds_point c) (diagBox_sound (holds_point c)) hc').plus
    (((holds_endpoints hx).minus (holds_point c)).times
    (derivativeBox_sound (holds_endpoints ht) (diagRange_sound ha.le hb.le ht)))

def checkW (a b : ℚ) : Bool := decide (0<a ∧ b<1) && (centeredResidual a b).zeroOrGreater

theorem checkW_sound (a b : ℚ) (h : checkW a b = true) (x : ℝ) (hx : Encloses a b x) :
    0 ≤ residualNumerator x := by
  simp only [checkW,Bool.and_eq_true,decide_eq_true_eq] at h
  exact of_nonneg_check (centeredResidual_sound h.1.1 h.1.2 hx) h.2

def checkW₂ (a b : ℚ) : Bool := decide (0≤a ∧ b≤1) &&
  (curvatureBox (endpoints a b) (diagRange a b)).zeroOrGreater

theorem checkW₂_sound (a b : ℚ) (h : checkW₂ a b = true) (x : ℝ) (hx : Encloses a b x) :
    0 ≤ residualSecond x := by
  simp only [checkW₂,Bool.and_eq_true,decide_eq_true_eq] at h
  exact of_nonneg_check (curvatureBox_sound (holds_endpoints hx) (diagRange_sound h.1.1 h.1.2 hx)) h.2

end Frankl.Numerics
