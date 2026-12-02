import Frankl.IntervalFunctions

namespace Frankl.Numerics
open Real LeanCert.Core Certificate Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

def exactTau := endpoints (49657476751153421/10^17) (49657476751153457/10^17)
theorem exactTau_sound : exactTau.Holds tau := by
  have h := contactRoot_mem
  norm_num [contactLo,contactHi] at h
  have h₀ : (0:ℝ) < contactRoot := by linarith [h.1]
  have h₁ : 0 < 1-contactRoot := by linarith [h.2]
  let a : ℝ := 69090773872540775/10^17
  let b : ℝ := 69090773872540776/10^17
  have hlo : a ≤ contactRoot := by dsimp [a]; linarith [h.1]
  have hhi : contactRoot ≤ b := by dsimp [b]; linarith [h.2]
  have A := pow_le_pow_left₀ (by norm_num [a] : 0≤a) hlo 2
  have B := pow_le_pow_left₀ h₀.le hhi 2
  have C := pow_le_pow_left₀ (by norm_num [b] : 0 ≤ 1-b) (sub_le_sub_left hhi 1) 2
  have D := pow_le_pow_left₀ h₁.le (sub_le_sub_left hlo 1) 2
  have Hd := mul_le_mul A C (sq_nonneg _) (sq_nonneg _)
  have Hu := mul_le_mul B D (sq_nonneg _) (sq_nonneg _)
  have hp : 0 < contactRoot^2*(1-contactRoot)^2 := by positivity
  dsimp [a,b] at A B Hd Hu
  apply holds_endpoints
  push_cast
  unfold tau
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem logTwoBox_sound : logTwoBox.Holds (log 2) := by
  apply holds_endpoints
  have H := log_limits 2 (by decide) 25
  have h₁ : (693147180559945309/10^18:ℚ) ≤ logCenter 2 25-logRadius 2 25 := by decide +kernel
  have h₂ : logCenter 2 25+logRadius 2 25 ≤ (693147180559945310/10^18:ℚ) := by decide +kernel
  simpa only [Rat.cast_ofNat] using
    And.intro ((Rat.cast_le (K := ℝ) |>.mpr h₁).trans H.1) (H.2.trans ((Rat.cast_le (K := ℝ)).mpr h₂))

def gainConstantBox := endpoints (16235550371205011/10^17) (16235550371205014/10^17)
def meanBox := endpoints (61711474003320219/10^17) (61711474003320222/10^17)
theorem gainConstantBox_sound : gainConstantBox.Holds baselineQ := by
  apply holds_endpoints; push_cast; exact baseline_constant_bounds.2.2
theorem meanBox_sound : meanBox.Holds baselineMean := by
  apply holds_endpoints; push_cast; exact ⟨baseline_constant_bounds.1,baseline_constant_bounds.2.1⟩

def unitInterval := endpoints 0 1
theorem unitInterval_sound {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : unitInterval.Holds x := by
  apply holds_endpoints; simpa only [Rat.cast_zero,Rat.cast_one] using And.intro hx.1 hx.2

def preciseDiag (X : Box) : Box :=
  X ⊠ X ⊠ (point 1 ⊞ exactTau ⊠ (point 1 ⊟ X) ⊠ (point 1 ⊟ X))
theorem preciseDiag_sound {X : Box} {x : ℝ} (hx : X.Holds x) : (preciseDiag X).Holds (diagonalInput x) := by
  simpa only [preciseDiag,diagonalInput_eq,Rat.cast_one,sq,mul_assoc] using
    (hx.times hx).times ((holds_point 1).plus ((exactTau_sound.times
      ((holds_point 1).minus hx)).times ((holds_point 1).minus hx)))

/-- Endpoint propagation for increasing functions on [0,1]. -/
def increasingRange (f : Box → Box) (a b : ℚ) : Box :=
  match f (point a),f (point b) with
  | some A,some B => endpoints A.lo B.hi
  | _,_ => none

theorem increasingRange_sound {f : Box → Box} {g : ℝ → ℝ}
    (hs : ∀ {X : Box} {x : ℝ}, X.Holds x → (f X).Holds (g x))
    (hm : MonotoneOn g (Set.Icc (0:ℝ) 1)) {a b : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) : (increasingRange f a b).Holds (g x) := by
  have h₀ : (0:ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨h₀.trans hx.1,hx.2.trans h₁⟩
  have A := hs (holds_point a)
  have B := hs (holds_point b)
  unfold increasingRange
  split <;> rename_i hL hR <;> first | trivial | skip
  rw [hL] at A
  rw [hR] at B
  apply holds_endpoints
  exact ⟨A.1.trans (hm ⟨h₀,hx.1.trans hu.2⟩ hu hx.1),
    (hm hu ⟨hu.1.trans hx.2,h₁⟩ hx.2).trans B.2⟩

def phiBox (U : Box) := (U.entropy ⊠ logTwoBox.inverse).root.both unitInterval
theorem phiBox_sound {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1)
    {U : Box} (hu : U.Holds (diagonalInput x)) : (phiBox U).Holds (phi x) := by
  apply Holds.both _ (unitInterval_sound (phi_unit h))
  simpa only [phi,div_eq_mul_inv] using
    ((hu.entropy (diagonalInput_unit h)).times logTwoBox_sound.inverse).root

inductive Piece where
  | baseline | linear | circle
  deriving DecidableEq, Repr

noncomputable def Piece.response : Piece → ℝ → ℝ
  | .baseline => baseResponse
  | .linear => id
  | .circle => circleResponse

def responseBox : Piece → Box → Box
  | .baseline,X => (Box.root exactTau ⊠ X) ⊠ (point 1 ⊟ X)
  | .linear,X => X
  | .circle,X => (point (1/2) ⊟ X ⊠ X).root

theorem responseBox_sound (p : Piece) {X : Box} {x : ℝ} (hx : X.Holds x) :
    (responseBox p X).Holds (p.response x) := by
  cases p with
  | baseline => simpa only [responseBox,Piece.response,baseResponse,Rat.cast_one] using
      ((exactTau_sound.root.times hx).times ((holds_point 1).minus hx))
  | linear => exact hx
  | circle => simpa only [responseBox,Piece.response,circleResponse,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,sq]
      using ((holds_point (1/2)).minus (hx.times hx)).root

def improvementBox (p : Piece) (X Φ : Box) : Box :=
  match p with
  | .baseline => point 0
  | .linear => (point (58/100) ⊠ (((point 2 ⊠ (X ⊠ X)).entropy ⊠ logTwoBox.inverse).root ⊟ Φ)).nonneg
  | .circle => (point (58/100) ⊠ (point 1 ⊟ Φ)).nonneg

def Matches (p : Piece) (x : ℝ) : Prop :=
  p.response x = calibratedResponse x ∧ (p = .circle → 1/2 ≤ x ∧ x ≤ 139/200)

theorem improvementBox_sound {p : Piece} {X Φ : Box} {x : ℝ} (hx : X.Holds x)
    (hφ : Φ.Holds (phi x)) (hu : x ∈ Set.Icc (0:ℝ) 1) (hp : Matches p x) :
    (improvementBox p X Φ).Holds (improvement x) := by
  obtain ⟨hm,hc⟩ := hp
  cases p with
  | baseline =>
    have hh : improvement x = 0 := by
      unfold improvement jointInput
      rw [←hm]
      simp [Piece.response,jointInput,phi,diagonalInput,sq]
    simpa [improvementBox,hh] using holds_point 0
  | circle =>
    apply Holds.nonneg _ (improvement_nonneg hu)
    have hc' := hc rfl
    have H := (holds_point (58/100)).times ((holds_point 1).minus hφ)
    unfold improvement jointInput
    rw [←hm]
    change Holds _ (58/100*(sqrt (binEntropy (jointInput circleResponse x x)/log 2)-phi x))
    rw [circle_diag hc'.1 hc'.2,show (1/2:ℝ)=2⁻¹ by norm_num,binEntropy_two_inv,
      div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',sqrt_one]
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using H
  | linear =>
    apply Holds.nonneg _ (improvement_nonneg hu)
    have had := calibrated_admissible x hu
    rw [←hm] at had
    change 0 ≤ x ∧ x ≤ min x (1-x) at had
    have hx' := had.2.trans (min_le_right ..)
    have hs := pow_le_pow_left₀ hu.1 (show x ≤ 1/2 by linarith) 2
    have hh : 2*x^2 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
    have hX := (holds_point 2).times (hx.times hx)
    simp only [Rat.cast_ofNat, ←sq] at hX
    have H := (holds_point (58/100)).times ((((hX.entropy hh).times logTwoBox_sound.inverse).root).minus hφ)
    have eqn : jointInput calibratedResponse x x = 2*x^2 := by unfold jointInput; rw [←hm]; change x*x+x*x=_; ring
    simpa only [improvement,eqn,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_inv,div_eq_mul_inv] using H

end Frankl.Numerics
