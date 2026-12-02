import Frankl.FeatureBoxes
import Frankl.ArcSquare
import Frankl.CalibratedBoxes

namespace Frankl.Numerics
open Real Set Finset Certificate Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

def powBox (X : Box) : ℕ → Box
  | 0 => point 1
  | k+1 => powBox X k ⊠ X

theorem powBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) (k : ℕ) : (powBox X k).Holds (x^k) := by
  induction k with
  | zero => simpa only [pow_zero,powBox,Rat.cast_one] using holds_point 1
  | succ k ih => simpa only [powBox,pow_succ] using ih.times hx

def secantBox (X Y : Box) : ℕ → Box
  | 0 => point 0
  | k+1 => X ⊠ secantBox X Y k ⊞ powBox Y k

theorem secantBox_sound {X Y : Box} {x y : ℝ} (hx : X.Holds x) (hy : Y.Holds y) (k : ℕ) :
    (secantBox X Y k).Holds (powerSecant x y k) := by
  induction k with
  | zero => simpa only [powerSecant,secantBox,Rat.cast_zero] using holds_point 0
  | succ k ih => exact (hx.times ih).plus (powBox_sound hy k)

def arcPartial (X Y : Box) : ℕ → Box
  | 0 => point 0
  | n+1 => arcPartial X Y n ⊞ point (1/(((n:ℚ)+1)*(n+2))) ⊠
    (powBox (point 1 ⊟ secantBox X Y (n+2)) 2).nonneg

theorem arcPartial_sound {X Y : Box} {x y : ℝ} (hx : X.Holds x) (hy : Y.Holds y) (k : ℕ) :
    (arcPartial X Y k).Holds (∑ n ∈ range k,kernelWeight n*(1-powerSecant x y (n+2))^2) := by
  induction k with
  | zero => simpa only [arcPartial,sum_range_zero,Rat.cast_zero] using holds_point 0
  | succ k ih =>
    rw [sum_range_succ]
    have H := secantBox_sound hx hy (k+2)
    have h1 := (holds_point 1).minus H
    simp only [Rat.cast_one] at h1
    have t := (powBox_sound h1 2).nonneg (sq_nonneg _)
    simpa only [arcPartial,kernelWeight,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_one,Rat.cast_ofNat] using ih.plus
        ((holds_point (1/(((k:ℚ)+1)*(k+2)))).times t)

def energyBox (X Y : Box) := arcPartial X Y 18 ⊞ point ((1-20*(139/200)^19)^2/19)

theorem energyBox_sound {X Y : Box} {x y : ℝ} (hx : X.Holds x) (hy : Y.Holds y) :
    (energyBox X Y).Holds (arcEnergyFloor x y) := by
  have ht := holds_point ((1-20*(139/200)^19)^2/19)
  rw [show (((1-20*(139/200)^19)^2/19:ℚ):ℝ) = (1-20*(139/200:ℝ)^19)^2/19 by norm_num] at ht
  exact (arcPartial_sound hx hy 18).plus ht

def ratioBox (X Y : Box) :=
  let fx := responseBox .circle X
  let fy := responseBox .circle Y
  let i := X ⊠ Y ⊞ fx ⊠ fy
  let left := qBox ⊠ powBox (X ⊟ Y) 2 ⊠ Box.inverse (point 4 ⊠ i ⊠ (point 1 ⊟ i))
  let slope := point 1 ⊞ powBox (X ⊞ Y) 2 ⊠ Box.inverse (powBox (fx ⊞ fy) 2)
  left ⊠ powBox slope 2

theorem ratioBox_sound {X Y : Box} {x y : ℝ} (hx : X.Holds x) (hy : Y.Holds y) :
    (ratioBox X Y).Holds (arcRatio x y) := by
  have hf := responseBox_sound Piece.circle hx
  have hg := responseBox_sound Piece.circle hy
  have hi := (hx.times hy).plus (hf.times hg)
  have hleft := (qBox_sound.times (powBox_sound (hx.minus hy) 2)).times
    (((holds_point 4).times hi).times ((holds_point 1).minus hi)).inverse
  have hz := (holds_point 1).plus ((powBox_sound (hx.plus hy) 2).times
    (powBox_sound (hf.plus hg) 2).inverse)
  simpa only [ratioBox,arcRatio,jointInput,Piece.response,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv]
    using hleft.times (powBox_sound hz 2)

def checkEnergy (a b c d : ℚ) : Bool :=
  let X := endpoints a b
  let Y := endpoints c d
  (Box.minus (energyBox X Y) (ratioBox X Y)).zeroOrGreater

def Rectangle (P : ℝ → ℝ → Prop) (a b c d : ℚ) : Prop :=
  ∀ x y, Encloses a b x → Encloses c d y → P x y

theorem energy_cell {a b c d : ℚ} (h : checkEnergy a b c d = true) :
    Rectangle (fun x y => arcRatio x y ≤ arcEnergyFloor x y) a b c d := by
  intro x y hx hy
  exact sub_nonneg.mp (of_nonneg_check ((energyBox_sound (holds_endpoints hx) (holds_endpoints hy)).minus
    (ratioBox_sound (holds_endpoints hx) (holds_endpoints hy))) h)

theorem rectangle_join_left {P : ℝ → ℝ → Prop} {a b c u v : ℚ}
    (h : Rectangle P a c u v) (h' : Rectangle P c b u v) : Rectangle P a b u v := by
  intro x y hx hy
  rcases le_total x (c:ℝ) with H|H
  · exact h x y ⟨hx.1,H⟩ hy
  · exact h' x y ⟨H,hx.2⟩ hy

theorem rectangle_join_right {P : ℝ → ℝ → Prop} {a b c u v : ℚ}
    (h : Rectangle P u v a c) (h' : Rectangle P u v c b) : Rectangle P u v a b := by
  intro x y hx hy
  rcases le_total y (c:ℝ) with H|H
  · exact h x y hx ⟨hy.1,H⟩
  · exact h' x y hx ⟨H,hy.2⟩

def checkAmplitude (a b : ℚ) : Bool := decide (0<a ∧ b<1) &&
  (Box.minus (point (13/100)) (arcGapBox a b).root).zeroOrGreater

theorem checkAmplitude_sound (a b : ℚ) (h : checkAmplitude a b = true) (x : ℝ) (hx : Encloses a b x) :
    sqrt (baselineQ-deficit x x) ≤ 13/100 := by
  simp only [checkAmplitude,Bool.and_eq_true,decide_eq_true_eq] at h
  have H := of_nonneg_check ((holds_point (13/100)).minus (arcGapBox_sound h.1.1 h.1.2 hx).root) h.2
  simpa only [Rat.cast_div,Rat.cast_ofNat,sub_nonneg] using H

end Frankl.Numerics
