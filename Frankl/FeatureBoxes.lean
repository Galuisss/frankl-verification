import Frankl.LocalBoxes
import Frankl.ResidualCheck
import Frankl.BaselineDiagonal

namespace Frankl.Numerics
open Real LeanCert.Core Certificate Box

def Box.below (I : Box) : Box := do
  let R ← I
  endpoints 0 R.hi

theorem Box.Holds.below {I : Box} {x v : ℝ} (h : I.Holds x) (hv : 0 ≤ v) (hu : v ≤ x) :
    I.below.Holds v := by
  cases I with
  | none => trivial
  | some R =>
    apply holds_endpoints
    exact ⟨by simpa using hv,hu.trans h.2⟩

def accurateDiagRange (a b : ℚ) := increasingRange preciseDiag a b

theorem accurateDiagRange_sound {a b : ℚ} {x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) :
    (accurateDiagRange a b).Holds (diagonalInput x) :=
  increasingRange_sound preciseDiag_sound diagonalInput_mono ha hb hx

def preciseDerivBox (X : Box) : Box :=
  Box.times (Box.times (point 2) X) (Box.plus (point 1) (Box.times (Box.times exactTau
    (Box.minus (point 1) X)) (Box.minus (point 1) (Box.times (point 2) X))))

theorem preciseDerivBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) :
    (preciseDerivBox X).Holds (diagonalDerivative x) := by
  simpa only [preciseDerivBox,Rat.cast_one,Rat.cast_ofNat,diagonalDerivative] using
    ((holds_point 2).times hx).times ((holds_point 1).plus ((exactTau_sound.times ((holds_point 1).minus hx)).times
    ((holds_point 1).minus ((holds_point 2).times hx))))

def preciseResidualBox (a b : ℚ) : Box :=
  let c := (a+b)/2
  let X := endpoints a b
  let C := point c
  let U := accurateDiagRange a b
  let D := Box.plus (Box.times (Box.times qBox (slopeBox U)) (preciseDerivBox X))
    (Box.times (point 2) (contactBox X))
  Box.plus (valueBox C (preciseDiag C)) (Box.times (Box.minus X C) D)

theorem preciseResidualBox_sound {a b : ℚ} {x : ℝ} (ha : 0<a) (hb : b<1) (hx : Encloses a b x) :
    (preciseResidualBox a b).Holds (residualNumerator x) := by
  let c := (a+b)/2
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (b:ℝ)<1 := by exact_mod_cast hb
  have hc : (c:ℝ) ∈ Set.Icc (a:ℝ) b := by
    dsimp [c]; push_cast; constructor <;> linarith [hx.1,hx.2]
  obtain ⟨t,ht,H⟩ := centered_formula hc hx fun v hv =>
    residual_hasDeriv ⟨ha'.trans_le hv.1,hv.2.trans_lt hb'⟩
  have hX := holds_endpoints ht
  have hD := ((qBox_sound.times (slopeBox_sound (accurateDiagRange_sound ha.le hb.le ht))).times
    (preciseDerivBox_sound hX)).plus ((holds_point 2).times (contactBox_sound hX))
  rw [H]
  exact (valueBox_sound (holds_point c) (preciseDiag_sound (holds_point c))
    ⟨ha'.le.trans hc.1,hc.2.trans hb'.le⟩).plus (((holds_endpoints hx).minus (holds_point c)).times hD)

def residualFeatureBox (a b : ℚ) (Φ : Box) : Box :=
  let coarse := (Box.times gainConstantBox Φ).below
  let X := endpoints a b
  let direct := Box.minus (Box.times gainConstantBox Φ) (Box.times (deficitBox X) Φ.inverse)
  let centered := if 0<a ∧ b<1 then Box.times (preciseResidualBox a b) Φ.inverse else none
  ((coarse.both direct).both centered).nonneg

theorem residualFeatureBox_sound {a b : ℚ} {x : ℝ} {Φ : Box}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) (hφ : Φ.Holds (phi x)) :
    (residualFeatureBox a b Φ).Holds (residualFeature x) := by
  have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr ha).trans hx.1,hx.2.trans (by exact_mod_cast hb)⟩
  obtain ⟨hl,hhi⟩ := residualFeature_bounds hu
  apply Holds.nonneg _ hl
  apply Holds.both
  · apply Holds.both ((gainConstantBox_sound.times hφ).below hl hhi)
    simpa only [residualFeature,div_eq_mul_inv] using
      (gainConstantBox_sound.times hφ).minus ((deficitBox_sound (holds_endpoints hx) hu).times hφ.inverse)
  · split_ifs with h
    · have H := (preciseResidualBox_sound h.1 h.2 hx).times hφ.inverse
      have hh : residualFeature x = residualNumerator x*(phi x)⁻¹ := by
        have hphi := phi_sq_eq hu
        unfold residualNumerator residualFeature
        rw [←hphi,show baselineQ=gainWeight*log 2 from rfl]
        by_cases hz : phi x=0
        · simp [hz]
        · field_simp
      rw [hh]; exact H
    · trivial

def arcGapBox (a b : ℚ) : Box :=
  let c := (a+b)/2
  let D := Box.times (point 2) (contactBox (endpoints a b))
  (Box.plus (Box.minus gainConstantBox (deficitBox (point c)))
    (Box.times (Box.minus (endpoints a b) (point c)) D)).nonneg

theorem arcGap_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ baselineQ-deficit x x :=
  sub_nonneg.mpr ((baseline_diagonal hx).trans (mul_le_mul_of_nonneg_left binEntropy_le_log_two
    (gainWeight_pos.trans' (by norm_num : (0:ℝ) ≤ 23/100))))

theorem arcGapBox_sound {a b : ℚ} {x : ℝ} (ha : 0<a) (hb : b<1) (hx : Encloses a b x) :
    (arcGapBox a b).Holds (baselineQ-deficit x x) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (b:ℝ)<1 := by exact_mod_cast hb
  have hxU : x ∈ Set.Icc (0:ℝ) 1 := ⟨ha'.le.trans hx.1,hx.2.trans hb'.le⟩
  apply Holds.nonneg _ (arcGap_nonneg hxU)
  let c := (a+b)/2
  have hc : (c:ℝ) ∈ Set.Icc (a:ℝ) b := by dsimp [c]; push_cast; constructor <;> linarith [hx.1,hx.2]
  have hD (v : ℝ) (hv : v ∈ Set.Icc (a:ℝ) b) :
      HasDerivAt (fun s => baselineQ-deficit s s) (2*contactEquation v) v := by
    convert (deficit_diag_hasDeriv (x := v) ⟨ha'.trans_le hv.1,hv.2.trans_lt hb'⟩).const_sub baselineQ using 1
    ring
  obtain ⟨t,ht,H⟩ := centered_formula hc hx hD
  rw [H]
  have H' := (gainConstantBox_sound.minus (deficitBox_sound (holds_point c)
    ⟨ha'.le.trans hc.1,hc.2.trans hb'.le⟩)).plus (((holds_endpoints hx).minus (holds_point c)).times
    ((holds_point 2).times (contactBox_sound (holds_endpoints ht))))
  simpa only [Rat.cast_ofNat] using H'

end Frankl.Numerics
