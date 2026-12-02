import Frankl.IntervalFunctions
import Frankl.Tail

namespace Frankl.Numerics
open Real LeanCert.Core Certificate Box
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times

private theorem deficit_small_eq {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    deficit x x = (1-x)*(x*(log (1+x)-log (1-x)) + log (1-x^2)) := by
  rw [deficit_diag (Set.Ioo_subset_Icc_self hx),show 1-x^2=(1-x)*(1+x) by ring,
    log_mul (sub_pos.mpr hx.2).ne' (by linarith [hx.1])]
  ring

def smallDBox (X : Box) : Box :=
  let v := point 1 ⊟ X
  v ⊠ (X ⊠ ((point 1 ⊞ X).logarithm ⊟ v.logarithm) ⊞ (point 1 ⊟ X ⊠ X).logarithm)

theorem smallDBox_sound {X : Box} {x : ℝ} (hx : X.Holds x) (h : x ∈ Set.Ioo (0:ℝ) 1) :
    (smallDBox X).Holds (deficit x x) := by
  have hv := (holds_point 1).minus hx
  simpa only [smallDBox,Rat.cast_one,deficit_small_eq h,sq] using
    hv.times ((hx.times (((holds_point 1).plus hx).logarithm.minus hv.logarithm)).plus
      ((holds_point 1).minus (hx.times hx)).logarithm)

def clippedDBox (a b : ℚ) : Box :=
  let X := endpoints a b
  ((if b < 1/2 then smallDBox X else deficitBox X).both (endpoints 0 (b^2))).nonneg

theorem clippedDBox_sound {a b : ℚ} {x : ℝ} (ha : 0<a) (hb : b<1)
    (hx : Encloses a b x) : (clippedDBox a b).Holds (deficit x x) := by
  have h0 : (0:ℝ)<a := by exact_mod_cast ha
  have h1 : (b:ℝ)<1 := by exact_mod_cast hb
  have hu : x ∈ Set.Ioo (0:ℝ) 1 := ⟨h0.trans_le hx.1,hx.2.trans_lt h1⟩
  have hc := deficit_diag_nonneg (Set.Ioo_subset_Icc_self hu)
  have hc' := deficit_le_product (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hu)
  unfold clippedDBox
  apply Holds.nonneg _ hc
  apply Holds.both
  · split
    · exact smallDBox_sound (holds_endpoints hx) hu
    · exact deficitBox_sound (holds_endpoints hx) (Set.Ioo_subset_Icc_self hu)
  · apply holds_endpoints
    push_cast
    exact ⟨hc, le_trans hc' (by nlinarith [pow_le_pow_left₀ hu.1.le hx.2 2])⟩

def tailDiffBox (a b : ℚ) : Box :=
  let X := endpoints a b
  let h := X.entropy
  let u := (diagRange a b).entropy
  let B := Box.minimum (Box.root (X ⊠ h)) (point (3/2) ⊠ h)
  let first := Box.times B (Box.inverse (Box.times (point 2) (Box.root (point (167/200)))))
  let second := Box.root (point (3/4*37/10) ⊠ qBox ⊠ u)
  Box.minus (Box.plus first second) (Box.root (point (13/2) ⊠ clippedDBox a b))

def checkTail (a b : ℚ) : Bool := decide (0<a ∧ b<1) && (tailDiffBox a b).zeroOrGreater

def ScalarTail (x : ℝ) : Prop :=
  sqrt ((13/2)*deficit x x) ≤ clippedFeature x/(2*sqrt (167/200)) +
    sqrt ((3/4)*(37/10)*gainWeight*binEntropy (diagonalInput x))

theorem checkTail_sound (a b : ℚ) (hc : checkTail a b = true) (x : ℝ) (hx : Encloses a b x) :
    ScalarTail x := by
  simp only [checkTail,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr hc.1.1.le).trans hx.1,
    hx.2.trans (by exact_mod_cast hc.1.2.le)⟩
  have xh := holds_endpoints hx
  have hh := xh.entropy hu
  have u := (diagRange_sound hc.1.1.le hc.1.2.le hx).entropy (diagonalInput_unit hu)
  have B := ((xh.times hh).root).minimum ((holds_point (3/2)).times hh)
  have H := (B.times (((holds_point 2).times (holds_point (167/200)).root).inverse)).plus
      ((((holds_point (3/4*37/10)).times qBox_sound).times u).root)
  have H' := H.minus (((holds_point (13/2)).times (clippedDBox_sound hc.1.1 hc.1.2 hx)).root)
  have hzero := of_nonneg_check H' hc.2
  push_cast at hzero
  unfold ScalarTail clippedFeature
  rw [div_eq_mul_inv]
  convert sub_nonneg.mp hzero using 1 <;> ring_nf

theorem end_scalarTail {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (he : x ≤ 1/65536 ∨ 1-1/65536 ≤ x) :
    ScalarTail x := by
  have H := sqrt_le_sqrt (end_tail_budget hx he)
  have H' : 0 ≤ clippedFeature x := le_min (sqrt_nonneg _) (mul_nonneg (by norm_num)
    (binEntropy_nonneg hx.1 hx.2))
  exact H.trans (le_add_of_nonneg_left (div_nonneg H' (by positivity)))

end Frankl.Numerics
