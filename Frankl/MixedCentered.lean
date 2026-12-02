import Frankl.MixedGradient
import Frankl.ResidualCheck

namespace Frankl.Numerics
open Real Set Certificate Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

def centeredK (p q : Piece) (a b c d : ℚ) : Box :=
  if domainCheck p a b && domainCheck q c d then
    let U := point ((a+b)/2)
    let V := point ((c+d)/2)
    let X := endpoints a b
    let Y := endpoints c d
    kBox p q U V ⊞ (X ⊟ U) ⊠ dxBox p q X Y ⊞ (Y ⊟ V) ⊠ dxBox q p Y X
  else none

theorem centeredK_sound {p q : Piece} {a b c d : ℚ} {x y : ℝ}
    (hx : Encloses a b x) (hy : Encloses c d y) : (centeredK p q a b c d).Holds (mixedK p q x y) := by
  unfold centeredK
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hp,hq⟩ := h
    let u := (a+b)/2
    let v := (c+d)/2
    have hu : Encloses a b (u:ℝ) := by dsimp [u,Encloses]; push_cast; constructor <;> linarith [hx.1,hx.2]
    have hv : Encloses c d (v:ℝ) := by dsimp [v,Encloses]; push_cast; constructor <;> linarith [hy.1,hy.2]
    obtain ⟨s,hs,hs'⟩ := centered_formula hu hx (fun z hz => mixedK_hasDeriv
      (domainCheck_sound hp hz) (domainCheck_sound hq hy))
    obtain ⟨t,ht,ht'⟩ := centered_formula hv hy (fun z hz => mixedK_hasDeriv
      (domainCheck_sound hq hz) (domainCheck_sound hp hu))
    rw [mixedK_comm q p y,mixedK_comm q p (v:ℝ)] at ht'
    have eqn : mixedK p q x y = mixedK p q u v + (x-u)*mixedKx p q s y + (y-v)*mixedKx q p t u := by
      linarith only [hs',ht']
    rw [eqn]
    apply Holds.plus
    · exact (kBox_sound (holds_point u) (holds_point v) (domainCheck_sound hp hu) (domainCheck_sound hq hv)).plus
        (((holds_endpoints hx).minus (holds_point u)).times (dxBox_sound (holds_endpoints hs) (holds_endpoints hy) (domainCheck_sound hq hy)))
    · exact ((holds_endpoints hy).minus (holds_point v)).times (dxBox_sound (holds_endpoints ht)
        (holds_endpoints hu) (domainCheck_sound hp hu))
  · trivial

def checkMixedCentered (S R : Region) : Bool :=
  checkMixed S R || (decide (0<S.lo ∧ S.hi<1 ∧ 0≤R.lo ∧ R.hi≤1) &&
    (Box.minus (centeredK .circle R.piece S.lo S.hi R.lo R.hi)
      (Box.times (arcInBox S) (arcOutBox R))).zeroOrGreater)

theorem mixed_centered_cell {S R : Region} (h : checkMixedCentered S R = true) :
    Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) S R := by
  simp only [checkMixedCentered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨⟨hs,hs',hr,hr'⟩,hc⟩
  · exact mixed_cell h
  intro x y hx hy hxJ hyJ
  have yu : y ∈ Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr hr).trans hy.1.1,hy.1.2.trans (by exact_mod_cast hr')⟩
  have Bx := (arcGapBox_sound hs hs' hx.1).root
  have Py := regionPhi_sound hr hr' hy.1
  have Ay := improvementBox_sound (holds_endpoints hy.1) Py yu hy.2
  have By := (Py.times ((residualFeatureBox_sound hr hr' hy.1 Py).plus
    (((holds_point 2).times gainConstantBox_sound).times Ay))).root
  have H := sub_nonneg.mp (of_nonneg_check ((centeredK_sound (p:=.circle) (q:=R.piece) hx.1 hy.1).minus
    (Bx.times By)) hc)
  have HE : mixedK .circle R.piece x y = gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y := by
    unfold mixedK jointInput
    rw [hy.2.1]
    simp [Piece.response,arcResponse,hxJ,hyJ]
  rw [HE] at H
  simpa only [ArcAt,amplitude,ite_eq_left hxJ,ite_eq_right hyJ,Rat.cast_ofNat] using H


end Frankl.Numerics
