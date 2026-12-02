import Frankl.FeatureBoxes
import Frankl.CalibratedBoxes

namespace Frankl.Numerics
open Real Set Certificate Box

def ArcAt (x y : ℝ) := amplitude x*amplitude y ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y

def arcInBox (S : Region) := Box.root (arcGapBox S.lo S.hi)

def arcOutBox (R : Region) :=
  let Φ := regionPhi R
  let d := residualFeatureBox R.lo R.hi Φ
  Box.root (Box.times Φ (Box.plus d (Box.times (Box.times (point 2) gainConstantBox) (regionA R))))

def mixedBox (S R : Region) :=
  let X := regionX S
  let Y := regionX R
  let xy := Box.times X Y
  let i := Box.plus xy (Box.times (responseBox .circle X) (responseBox R.piece Y))
  let D := Box.minus (Box.plus (Box.times X Y.entropy) (Box.times Y X.entropy)) xy.entropy
  Box.minus (Box.minus (Box.times qBox i.entropy) D) (Box.times (arcInBox S) (arcOutBox R))

def checkMixed (S R : Region) := decide (0<S.lo ∧ S.hi<1 ∧ 0≤R.lo ∧ R.hi≤1) && (mixedBox S R).zeroOrGreater

theorem mixed_cell {S R : Region} (hc : checkMixed S R = true) :
    Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) S R := by
  simp only [checkMixed,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hs,hs',hr,hr'⟩,hcheck⟩ := hc
  intro x y hx hy hxJ hyJ
  have hxU : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hxJ.1],by linarith [hxJ.2]⟩
  have hyU : y ∈ Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr hr).trans hy.1.1,hy.1.2.trans (by exact_mod_cast hr')⟩
  have hX := holds_endpoints hx.1
  have hY := holds_endpoints hy.1
  have h1 := responseBox_sound Piece.circle hX
  have h2 := responseBox_sound R.piece hY
  have ex : circleResponse x = arcResponse x := by simp [arcResponse,hxJ]
  have ey : R.piece.response y = arcResponse y := by simpa [arcResponse,hyJ] using hy.2.1
  change (responseBox .circle _).Holds (circleResponse x) at h1
  rw [ex] at h1
  rw [ey] at h2
  have Hx := arc_admissible _ hxU
  have Hy := arc_admissible _ hyU
  have hIx : IsResponse x (arcResponse x) := ⟨Hx.1,le_min_iff.mp Hx.2⟩
  have hIy : IsResponse y (arcResponse y) := ⟨Hy.1,le_min_iff.mp Hy.2⟩
  have hI := ((hX.times hY).plus (h1.times h2)).entropy (hIx.joint hIy)
  have hxy : x*y ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hxU.1 hyU.1,(mul_le_of_le_one_left hyU.1 hxU.2).trans hyU.2⟩
  have hD := ((hX.times (hY.entropy hyU)).plus (hY.times (hX.entropy hxU))).minus ((hX.times hY).entropy hxy)
  have hB₁ := (arcGapBox_sound hs hs' hx.1).root
  have hΦ := regionPhi_sound hr hr' hy.1
  have hA := improvementBox_sound hY hΦ hyU hy.2
  have hB₂ := (hΦ.times ((residualFeatureBox_sound hr hr' hy.1 hΦ).plus
    (((holds_point 2).times gainConstantBox_sound).times hA))).root
  have HH := ((qBox_sound.times hI).minus hD).minus (hB₁.times hB₂)
  have Hf := of_nonneg_check HH hcheck
  simpa only [ArcAt,amplitude,if_pos hxJ,if_neg hyJ,Rat.cast_ofNat,sub_nonneg,jointInput,deficit] using Hf

end Frankl.Numerics
