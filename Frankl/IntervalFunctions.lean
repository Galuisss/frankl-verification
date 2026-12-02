import Frankl.IntervalEval
import Frankl.MomentEnvelope
import Frankl.Residual

namespace Frankl.Numerics
open LeanCert.Core Certificate

namespace Box
def both (I J : Box) : Box :=
  match I,J with
  | none,K | K,none => K
  | some R,some S => endpoints (max R.lo S.lo) (min R.hi S.hi)

theorem Holds.both {I J : Box} {x : ℝ} (hI : I.Holds x) (hJ : J.Holds x) : (both I J).Holds x := by
  cases I <;> cases J
  · trivial
  · exact hJ
  · exact hI
  · apply holds_endpoints
    push_cast
    exact ⟨max_le hI.1 hJ.1,le_min hI.2 hJ.2⟩

def nonneg (I : Box) : Box := do
  let R ← I
  endpoints (max 0 R.lo) R.hi

theorem Holds.nonneg {I : Box} {x : ℝ} (h : I.Holds x) (hx : 0 ≤ x) : (nonneg I).Holds x := by
  cases I with
  | none => trivial
  | some R =>
    apply holds_endpoints
    push_cast
    exact ⟨max_le hx h.1,h.2⟩

def minimum := lift₂ (fun R S => ⟨min R.lo S.lo,min R.hi S.hi,min_le_min R.le S.le⟩)
theorem Holds.minimum {I J : Box} {x y : ℝ} (hI : I.Holds x) (hJ : J.Holds y) :
    (minimum I J).Holds (min x y) := by
  apply lift₂_sound _ hI hJ
  intro R S a b ha hb
  simp only [IntervalRat.mem_def,Rat.cast_min] at *
  exact ⟨min_le_min ha.1 hb.1,min_le_min ha.2 hb.2⟩

def window (a b : ℚ) : Box := endpoints a b
def zeroOrGreater (I : Box) : Bool := match I with
  | some R => decide (0 ≤ R.lo)
  | none => false
theorem of_nonneg_check {I : Box} {x : ℝ} (hx : I.Holds x) (h : I.zeroOrGreater = true) : 0 ≤ x := by
  cases I with
  | none => contradiction
  | some R =>
    change decide (0 ≤ R.lo) = true at h
    exact (Rat.cast_nonneg.mpr (of_decide_eq_true h)).trans hx.1

end Box

open Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

def tauBox := endpoints (49657/100000) (49658/100000)
def qBox := endpoints (23422948006640438/10^17) (23422948006640444/10^17)
def logTwoBox := endpoints (693147180559945309/10^18) (693147180559945310/10^18)

theorem tauBox_sound : tauBox.Holds tau := by
  apply holds_endpoints
  push_cast
  exact ⟨tau_precise.1.le,tau_precise.2.le⟩

theorem qBox_sound : qBox.Holds gainWeight := by
  apply holds_endpoints
  push_cast
  unfold gainWeight
  constructor <;> linarith [baseline_constant_bounds.1,baseline_constant_bounds.2.1]

def diagBox (X : Box) : Box :=
  X ⊠ X ⊠ (point 1 ⊞ tauBox ⊠ (point 1 ⊟ X) ⊠ (point 1 ⊟ X))

theorem diagBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) : (diagBox X).Holds (diagonalInput x) := by
  have h := (hx.times hx).times ((holds_point 1).plus
    ((tauBox_sound.times ((holds_point 1).minus hx)).times ((holds_point 1).minus hx)))
  simpa only [diagBox,Rat.cast_one,diagonalInput_eq,sq,mul_assoc] using h

def diagRange (a b : ℚ) : Box :=
  match diagBox (point a),diagBox (point b) with
  | some A,some B => endpoints A.lo B.hi
  | _,_ => none

theorem diagRange_sound {a b : ℚ} {x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x) :
    (diagRange a b).Holds (diagonalInput x) := by
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  have hax := diagonalInput_mono ⟨ha',hx.1.trans (hx.2.trans hb')⟩
    ⟨ha'.trans hx.1,hx.2.trans hb'⟩ hx.1
  have hxb := diagonalInput_mono ⟨ha'.trans hx.1,hx.2.trans hb'⟩
    ⟨ha'.trans (hx.1.trans hx.2),hb'⟩ hx.2
  have A := diagBox_sound (holds_point a)
  have B := diagBox_sound (holds_point b)
  unfold diagRange
  split <;> rename_i h₁ h₂ <;> first | trivial | skip
  apply holds_endpoints
  rw [h₁] at A
  rw [h₂] at B
  exact ⟨A.1.trans hax,hxb.trans B.2⟩

def diagDerivBox (X : Box) : Box :=
  point 2 ⊠ X ⊠ (point 1 ⊞ tauBox ⊠ (point 1 ⊟ X) ⊠ (point 1 ⊟ point 2 ⊠ X))

theorem diagDerivBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) : (diagDerivBox X).Holds (diagonalDerivative x) := by
  simpa only [diagDerivBox,Rat.cast_one,Rat.cast_ofNat,diagonalDerivative] using
    ((holds_point 2).times hx).times ((holds_point 1).plus ((tauBox_sound.times ((holds_point 1).minus hx)).times
    ((holds_point 1).minus ((holds_point 2).times hx))))

def diagSecondBox (X : Box) : Box :=
  point 2 ⊞ tauBox ⊠ (point 2 ⊟ point 12 ⊠ X ⊞ point 12 ⊠ (X ⊠ X))

theorem diagSecondBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) : (diagSecondBox X).Holds (diagonalSecond x) := by
  simpa only [diagSecondBox,Rat.cast_ofNat,diagonalSecond,sq] using (holds_point 2).plus (tauBox_sound.times
    (((holds_point 2).minus ((holds_point 12).times hx)).plus ((holds_point 12).times (hx.times hx))))

def deficitBox (X : Box) : Box :=
  let v := point 1 ⊟ X
  let w := point 1 ⊞ X
  v ⊠ (w ⊠ w.logarithm ⊞ v ⊠ v.logarithm)

theorem deficitBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) (hu : x ∈ Set.Icc (0:ℝ) 1) :
    (deficitBox X).Holds (deficit x x) := by
  have hv := (holds_point 1).minus hx
  have hw := (holds_point 1).plus hx
  simpa only [deficitBox,Rat.cast_one, deficit_diag hu] using hv.times ((hw.times hw.logarithm).plus (hv.times hv.logarithm))

def contactBox (X : Box) : Box :=
  let v := point 1 ⊟ X
  v ⊠ v.logarithm ⊞ X ⊠ (point 1 ⊞ X).logarithm

theorem contactBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) : (contactBox X).Holds (contactEquation x) := by
  have hv := (holds_point 1).minus hx
  simpa only [contactBox,Rat.cast_one,contactEquation] using (hv.times hv.logarithm).plus (hx.times ((holds_point 1).plus hx).logarithm)

def slopeBox (X : Box) : Box := (point 1 ⊟ X).logarithm ⊟ X.logarithm
theorem slopeBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) : (slopeBox X).Holds (logSlope x) := by
  simpa only [slopeBox,Rat.cast_one,logSlope] using ((holds_point 1).minus hx).logarithm.minus hx.logarithm

end Frankl.Numerics
