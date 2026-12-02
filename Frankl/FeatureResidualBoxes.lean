import Frankl.FeatureBoxes

/-! Signed derivative enclosures and shared endpoint bounds for feature replay. -/

namespace Frankl.Numerics
open Real Set Certificate Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

private theorem residualFeature_eq_numerator {x : ℝ} (hu : x ∈ Icc (0:ℝ) 1) :
    residualFeature x = residualNumerator x*(phi x)⁻¹ := by
  have hphi := phi_sq_eq hu
  unfold residualNumerator residualFeature
  rw [←hphi, show baselineQ=gainWeight*log 2 from rfl]
  by_cases hz : phi x=0
  · simp [hz]
  · field_simp

def residualSlopeBox (a b : ℚ) : Box :=
  qBox ⊠ slopeBox (accurateDiagRange a b) ⊠ preciseDerivBox (endpoints a b) ⊞
    point 2 ⊠ contactBox (endpoints a b)

theorem residualSlopeBox_sound {a b : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) :
    (residualSlopeBox a b).Holds (residualDerivative x) := by
  simpa only [residualSlopeBox, residualDerivative, Rat.cast_ofNat] using
    ((qBox_sound.times (slopeBox_sound (accurateDiagRange_sound ha hb hx))).times
      (preciseDerivBox_sound (holds_endpoints hx))).plus
        ((holds_point 2).times (contactBox_sound (holds_endpoints hx)))

noncomputable def phiSlope (x : ℝ) : ℝ :=
  logSlope (diagonalInput x)*diagonalDerivative x/(2*log 2*phi x)

noncomputable def residualFeatureSlope (x : ℝ) : ℝ :=
  (baselineQ+deficit x x/(phi x)^2)*phiSlope x+2*contactEquation x/phi x

theorem phiSlope_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt phi (phiSlope x) x := by
  have hu := diagonalInput_interior hx
  have hlog : 0 < log 2 := log_pos (by norm_num : (1:ℝ)<2)
  have hp := div_pos (binEntropy_pos hu.1 hu.2) hlog
  have H := (((hasDerivAt_binEntropy hu.1.ne' hu.2.ne).comp x
    (diagonalInput_hasDeriv x)).div_const (log 2)).sqrt hp.ne'
  simp only [Function.comp_apply] at H
  convert H using 1
  · rfl
  · unfold phiSlope phi logSlope
    field_simp [(sqrt_pos.mpr hp).ne', hlog.ne']

theorem residualFeatureSlope_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt residualFeature (residualFeatureSlope x) x := by
  have hu := diagonalInput_interior hx
  have hφ : phi x ≠ 0 := (sqrt_pos.mpr
    (div_pos (binEntropy_pos hu.1 hu.2) (log_pos (by norm_num : (1:ℝ)<2)))).ne'
  have H := ((phiSlope_hasDeriv hx).const_mul baselineQ).sub
    ((deficit_diag_hasDeriv hx).div (phiSlope_hasDeriv hx) hφ)
  convert H using 1
  · rfl
  · unfold residualFeatureSlope
    field_simp
    ring

def phiSlopeBox (a b : ℚ) (Φ : Box) : Box :=
  slopeBox (accurateDiagRange a b) ⊠ preciseDerivBox (endpoints a b) ⊠
    (point 2 ⊠ logTwoBox ⊠ Φ).inverse

theorem phiSlopeBox_sound {a b : ℚ} {Φ : Box} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) (hΦ : Φ.Holds (phi x)) :
    (phiSlopeBox a b Φ).Holds (phiSlope x) := by
  simpa only [phiSlopeBox, phiSlope, div_eq_mul_inv, Rat.cast_ofNat] using
    ((slopeBox_sound (accurateDiagRange_sound ha hb hx)).times
      (preciseDerivBox_sound (holds_endpoints hx))).times
        (((holds_point 2).times logTwoBox_sound).times hΦ).inverse

def residualFeatureSlopeBox (a b : ℚ) : Box :=
  let X := endpoints a b
  let Φ := phiBox (accurateDiagRange a b)
  (gainConstantBox ⊞ deficitBox X ⊠ Φ.inverse ⊠ Φ.inverse) ⊠ phiSlopeBox a b Φ ⊞
    point 2 ⊠ contactBox X ⊠ Φ.inverse

theorem residualFeatureSlopeBox_sound {a b : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) :
    (residualFeatureSlopeBox a b).Holds (residualFeatureSlope x) := by
  have hu : x ∈ Icc (0:ℝ) 1 :=
    ⟨(Rat.cast_nonneg.mpr ha).trans hx.1, hx.2.trans (by exact_mod_cast hb)⟩
  have hΦ := phiBox_sound hu (accurateDiagRange_sound ha hb hx)
  have H := ((gainConstantBox_sound.plus (((deficitBox_sound (holds_endpoints hx) hu).times
    hΦ.inverse).times hΦ.inverse)).times (phiSlopeBox_sound ha hb hx hΦ)).plus
      (((holds_point 2).times (contactBox_sound (holds_endpoints hx))).times hΦ.inverse)
  simpa only [residualFeatureSlopeBox, residualFeatureSlope, div_eq_mul_inv, inv_pow,
    pow_two, mul_inv_rev, Rat.cast_ofNat, mul_assoc] using H

theorem phi_mul_residualFeature {x : ℝ} (hu : x ∈ Icc (0:ℝ) 1) :
    phi x*residualFeature x = residualNumerator x := by
  by_cases h0 : x=0
  · subst x
    simp [phi, residualFeature, residualNumerator, deficit, diagonalInput, baseResponse]
  by_cases h1 : x=1
  · subst x
    simp [phi, residualFeature, residualNumerator, deficit, diagonalInput, baseResponse]
  have hi := diagonalInput_interior
    (show x ∈ Ioo (0:ℝ) 1 from ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩)
  have hφ : phi x ≠ 0 := (sqrt_pos.mpr
    (div_pos (binEntropy_pos hi.1 hi.2) (log_pos (by norm_num : (1:ℝ)<2)))).ne'
  rw [residualFeature_eq_numerator hu]
  field_simp

theorem baseline_amplitude_eq {x : ℝ} (hu : x ∈ Icc (0:ℝ) 1)
    (hm : Matches .baseline x) (ha : x ∉ arcBand) :
    amplitude x = sqrt (residualNumerator x) := by
  have hA : improvement x=0 := by
    unfold improvement jointInput
    rw [←hm.1]
    simp [Piece.response, phi, diagonalInput, sq]
  simp only [amplitude, ite_eq_right ha, hA, mul_zero, add_zero, phi_mul_residualFeature hu]

def checkSlopeSign (increasing : Bool) (S : Box) : Bool :=
  if increasing then S.zeroOrGreater else (point 0 ⊟ S).zeroOrGreater

theorem checkSlopeSign_sound {increasing : Bool} {S : Box} {v : ℝ}
    (hS : S.Holds v) (hcheck : checkSlopeSign increasing S=true) :
    if increasing then 0 ≤ v else v ≤ 0 := by
  cases increasing with
  | false =>
    have H := of_nonneg_check ((holds_point 0).minus hS) hcheck
    simpa using H
  | true => exact of_nonneg_check hS hcheck

def endpointHull (increasing : Bool) (L R : Box) : Box :=
  match L, R with
  | some A, some B =>
    if increasing then endpoints A.lo B.hi else endpoints B.lo A.hi
  | _, _ => none

theorem endpointHull_sound {increasing : Bool} {L R : Box} {l v r : ℝ}
    (hL : L.Holds l) (hR : R.Holds r)
    (hv : if increasing then l ≤ v ∧ v ≤ r else r ≤ v ∧ v ≤ l) :
    (endpointHull increasing L R).Holds v := by
  cases L with
  | none => trivial
  | some A =>
    cases R with
    | none => trivial
    | some B =>
      cases increasing with
      | false => exact holds_endpoints ⟨hR.1.trans hv.1, hv.2.trans hL.2⟩
      | true => exact holds_endpoints ⟨hL.1.trans hv.1, hv.2.trans hR.2⟩

def residualFeatureValueBox (c : ℚ) : Box :=
  let C := point c
  let Φ := phiBox (preciseDiag C)
  (gainConstantBox ⊠ Φ ⊟ deficitBox C ⊠ Φ.inverse).nonneg

theorem residualFeatureValueBox_sound {c : ℚ} (hc : (c:ℝ) ∈ Icc (0:ℝ) 1) :
    (residualFeatureValueBox c).Holds (residualFeature c) := by
  have hΦ := phiBox_sound hc (preciseDiag_sound (holds_point c))
  apply Holds.nonneg _ (residualFeature_bounds hc).1
  simpa only [residualFeature, div_eq_mul_inv] using
    (gainConstantBox_sound.times hΦ).minus ((deficitBox_sound (holds_point c) hc).times hΦ.inverse)

def residualFeatureMonotoneBox (increasing : Bool) (a b : ℚ) : Box :=
  endpointHull increasing (residualFeatureValueBox a) (residualFeatureValueBox b)

def baselineAmplitudeValueBox (c : ℚ) : Box :=
  (valueBox (point c) (preciseDiag (point c))).root

def baselineAmplitudeMonotoneBox (increasing : Bool) (a b : ℚ) : Box :=
  endpointHull increasing (baselineAmplitudeValueBox a) (baselineAmplitudeValueBox b)

def arcAmplitudeValueBox (c : ℚ) : Box :=
  (gainConstantBox ⊟ deficitBox (point c)).root

def arcAmplitudeMonotoneBox (increasing : Bool) (a b : ℚ) : Box :=
  endpointHull increasing (arcAmplitudeValueBox a) (arcAmplitudeValueBox b)

theorem monotoneOn_Icc_join {β : Type*} [Preorder β] {f : ℝ → β} {a m b : ℝ}
    (hL : MonotoneOn f (Icc a m)) (hR : MonotoneOn f (Icc m b)) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases le_total y m with hym | hmy
  · exact hL ⟨hx.1, hxy.trans hym⟩ ⟨hy.1, hym⟩ hxy
  · rcases le_total x m with hxm | hmx
    · exact (hL ⟨hx.1, hxm⟩ ⟨hx.1.trans hxm, le_rfl⟩ hxm).trans
        (hR ⟨le_rfl, hmy.trans hy.2⟩ ⟨hmy, hy.2⟩ hmy)
    · exact hR ⟨hmx, hx.2⟩ ⟨hmx.trans hxy, hy.2⟩ hxy

theorem antitoneOn_Icc_join {β : Type*} [Preorder β] {f : ℝ → β} {a m b : ℝ}
    (hL : AntitoneOn f (Icc a m)) (hR : AntitoneOn f (Icc m b)) :
    AntitoneOn f (Icc a b) :=
  monotoneOn_Icc_join (β := OrderDual β) hL hR

theorem monotoneOn_of_box_derivative {f f' : ℝ → ℝ} {a b : ℝ} {S : Box}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hS : ∀ t ∈ Icc a b, S.Holds (f' t)) (hsgn : checkSlopeSign true S=true) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  exact checkSlopeSign_sound (hS x (interior_subset hx)) hsgn

theorem antitoneOn_of_box_derivative {f f' : ℝ → ℝ} {a b : ℝ} {S : Box}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hS : ∀ t ∈ Icc a b, S.Holds (f' t)) (hsgn : checkSlopeSign false S=true) :
    AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  exact checkSlopeSign_sound (hS x (interior_subset hx)) hsgn

abbrev BoolMonotoneOn (f : ℝ → ℝ) (a b : ℝ) (increasing : Bool) : Prop :=
  if increasing then MonotoneOn f (Icc a b) else AntitoneOn f (Icc a b)

theorem BoolMonotoneOn.join {f : ℝ → ℝ} {a m b : ℝ} {increasing : Bool}
    (hL : BoolMonotoneOn f a m increasing) (hR : BoolMonotoneOn f m b increasing) :
    BoolMonotoneOn f a b increasing := by
  cases increasing with
  | false => exact antitoneOn_Icc_join hL hR
  | true => exact monotoneOn_Icc_join hL hR

theorem BoolMonotoneOn.mono {f : ℝ → ℝ} {a b c d : ℝ} {increasing : Bool}
    (h : BoolMonotoneOn f a b increasing) (hac : a ≤ c) (hdb : d ≤ b) :
    BoolMonotoneOn f c d increasing := by
  cases increasing with
  | false => exact AntitoneOn.mono h (Icc_subset_Icc hac hdb)
  | true => exact MonotoneOn.mono h (Icc_subset_Icc hac hdb)

theorem BoolMonotoneOn.mono_rat {f : ℝ → ℝ} {a b c d : ℚ} {increasing : Bool}
    (h : BoolMonotoneOn f (a:ℝ) b increasing) (hac : a ≤ c) (hdb : d ≤ b) :
    BoolMonotoneOn f (c:ℝ) d increasing :=
  h.mono (Rat.cast_le.mpr hac) (Rat.cast_le.mpr hdb)

theorem boolMonotoneOn_of_box_derivative {f f' : ℝ → ℝ} {a b : ℝ} {S : Box}
    {increasing : Bool} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hS : ∀ t ∈ Icc a b, S.Holds (f' t)) (hsgn : checkSlopeSign increasing S=true) :
    BoolMonotoneOn f a b increasing := by
  cases increasing with
  | false => exact antitoneOn_of_box_derivative hf hS hsgn
  | true => exact monotoneOn_of_box_derivative hf hS hsgn

theorem between_of_monotone {increasing : Bool} {β : Type*} [Preorder β]
    {f : ℝ → β} {a b x : ℝ} (hx : x ∈ Icc a b)
    (hm : if increasing then MonotoneOn f (Icc a b) else AntitoneOn f (Icc a b)) :
    if increasing then f a ≤ f x ∧ f x ≤ f b else f b ≤ f x ∧ f x ≤ f a := by
  have hab := hx.1.trans hx.2
  cases increasing with
  | false => exact ⟨hm hx (right_mem_Icc.mpr hab) hx.2, hm (left_mem_Icc.mpr hab) hx hx.1⟩
  | true => exact ⟨hm (left_mem_Icc.mpr hab) hx hx.1, hm hx (right_mem_Icc.mpr hab) hx.2⟩

theorem residualFeatureMonotoneBox_sound_of_monotone {increasing : Bool} {a b : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x)
    (hm : if increasing then MonotoneOn residualFeature (Icc (a:ℝ) b)
      else AntitoneOn residualFeature (Icc (a:ℝ) b)) :
    (residualFeatureMonotoneBox increasing a b).Holds (residualFeature x) := by
  have ha' : (0:ℝ)≤a := by exact_mod_cast ha
  have hb' : (b:ℝ)≤1 := by exact_mod_cast hb
  have hab := hx.1.trans hx.2
  exact endpointHull_sound
    (residualFeatureValueBox_sound ⟨ha', hab.trans hb'⟩)
    (residualFeatureValueBox_sound ⟨ha'.trans hab, hb'⟩) (between_of_monotone hx hm)

theorem baselineAmplitudeMonotoneBox_sound_of_monotone {increasing : Bool} {a b : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) (hm : Matches .baseline x)
    (harc : x ∉ arcBand) (hmono : if increasing then MonotoneOn residualNumerator (Icc (a:ℝ) b)
      else AntitoneOn residualNumerator (Icc (a:ℝ) b)) :
    (baselineAmplitudeMonotoneBox increasing a b).Holds (amplitude x) := by
  have ha' : (0:ℝ)≤a := by exact_mod_cast ha
  have hb' : (b:ℝ)≤1 := by exact_mod_cast hb
  have hab := hx.1.trans hx.2
  have hu : x ∈ Icc (0:ℝ) 1 := ⟨ha'.trans hx.1, hx.2.trans hb'⟩
  rw [baseline_amplitude_eq hu hm harc]
  apply endpointHull_sound
    (valueBox_sound (holds_point a) (preciseDiag_sound (holds_point a)) ⟨ha', hab.trans hb'⟩).root
    (valueBox_sound (holds_point b) (preciseDiag_sound (holds_point b)) ⟨ha'.trans hab, hb'⟩).root
  have H := between_of_monotone hx hmono
  cases increasing <;> exact ⟨sqrt_le_sqrt H.1, sqrt_le_sqrt H.2⟩

theorem arcAmplitudeMonotoneBox_sound_of_monotone {increasing : Bool} {a b : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) (harc : x ∈ arcBand)
    (hmono : if increasing then MonotoneOn (fun x => baselineQ-deficit x x) (Icc (a:ℝ) b)
      else AntitoneOn (fun x => baselineQ-deficit x x) (Icc (a:ℝ) b)) :
    (arcAmplitudeMonotoneBox increasing a b).Holds (amplitude x) := by
  have ha' : (0:ℝ)≤a := by exact_mod_cast ha
  have hb' : (b:ℝ)≤1 := by exact_mod_cast hb
  have hab := hx.1.trans hx.2
  unfold amplitude
  rw [ite_eq_left harc]
  apply endpointHull_sound
    (gainConstantBox_sound.minus (deficitBox_sound (holds_point a) ⟨ha', hab.trans hb'⟩)).root
    (gainConstantBox_sound.minus (deficitBox_sound (holds_point b) ⟨ha'.trans hab, hb'⟩)).root
  have H := between_of_monotone hx hmono
  cases increasing <;> exact ⟨sqrt_le_sqrt H.1, sqrt_le_sqrt H.2⟩

def checkResidualBox (I : Box) (lower upper : ℚ) : Bool :=
  match I with
  | none => false
  | some R => decide (lower ≤ R.lo ∧ R.hi ≤ upper)

theorem checkResidualBox_sound {I : Box} {lower upper : ℚ} {v : ℝ}
    (hI : I.Holds v) (hc : checkResidualBox I lower upper=true) :
    (lower:ℝ) ≤ v ∧ v ≤ (upper:ℝ) := by
  cases I with
  | none => simp [checkResidualBox] at hc
  | some R =>
    have H := of_decide_eq_true hc
    exact ⟨(Rat.cast_le.mpr H.1).trans hI.1, hI.2.trans (Rat.cast_le.mpr H.2)⟩

end Frankl.Numerics
