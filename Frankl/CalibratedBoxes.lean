import Frankl.LocalBoxes
import Frankl.CellCover

namespace Frankl.Numerics
open Real Certificate Box

structure Region where
  lo : ℚ
  hi : ℚ
  piece : Piece
  deriving Repr

def Region.Valid (R : Region) (x : ℝ) : Prop :=
  Encloses R.lo R.hi x ∧ Matches R.piece x

def CalibratedAt (x y : ℝ) : Prop :=
  log 2*(phi x*phi y + phi x*improvement y + improvement x*phi y) ≤
    binEntropy (jointInput calibratedResponse x y)

def regionX (R : Region) := endpoints R.lo R.hi
def regionPhi (R : Region) := phiBox (increasingRange preciseDiag R.lo R.hi)
def regionA (R : Region) := improvementBox R.piece (regionX R) (regionPhi R)

theorem regionPhi_sound {R : Region} {x : ℝ} (hl : 0 ≤ R.lo) (hr : R.hi ≤ 1)
    (hx : Encloses R.lo R.hi x) : (regionPhi R).Holds (phi x) := by
  have hI : x ∈ Set.Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr hl).trans hx.1,
    hx.2.trans (by exact_mod_cast hr)⟩
  exact phiBox_sound hI (increasingRange_sound preciseDiag_sound diagonalInput_mono hl hr hx)

def calibratedBox (S R : Region) : Box :=
  let X := regionX S
  let Y := regionX R
  let U := Box.plus (Box.times X Y)
    (Box.times (responseBox S.piece X) (responseBox R.piece Y))
  let p := regionPhi S
  let q := regionPhi R
  let sum := Box.plus (Box.plus (Box.times p q) (Box.times p (regionA R))) (Box.times (regionA S) q)
  Box.minus U.entropy (Box.times logTwoBox sum)

def checkCalibrated (S R : Region) : Bool :=
  decide (0 ≤ S.lo ∧ S.hi ≤ 1 ∧ 0 ≤ R.lo ∧ R.hi ≤ 1) && (calibratedBox S R).zeroOrGreater

def Rect (P : ℝ → ℝ → Prop) (S R : Region) : Prop :=
  ∀ x y, S.Valid x → R.Valid y → P x y

theorem calibrated_cell {S R : Region} (hh : checkCalibrated S R = true) : Rect CalibratedAt S R := by
  simp only [checkCalibrated,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hs,hs',hr,hr'⟩,hc⟩ := hh
  intro x y hx hy
  have hux : x ∈ Set.Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr hs).trans hx.1.1,
    hx.1.2.trans (by exact_mod_cast hs')⟩
  have huy : y ∈ Set.Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr hr).trans hy.1.1,
    hy.1.2.trans (by exact_mod_cast hr')⟩
  have hX := holds_endpoints hx.1
  have hY := holds_endpoints hy.1
  have h1 := responseBox_sound S.piece hX
  have h2 := responseBox_sound R.piece hY
  rw [hx.2.1] at h1
  rw [hy.2.1] at h2
  have Hx := calibrated_admissible _ hux
  have Hy := calibrated_admissible _ huy
  have hIx : IsResponse x (calibratedResponse x) := ⟨Hx.1,le_min_iff.mp Hx.2⟩
  have hIy : IsResponse y (calibratedResponse y) := ⟨Hy.1,le_min_iff.mp Hy.2⟩
  have hI := ((hX.times hY).plus (h1.times h2)).entropy (hIx.joint hIy)
  have Px := regionPhi_sound hs hs' hx.1
  have Py := regionPhi_sound hr hr' hy.1
  have Ax := improvementBox_sound hX Px hux hx.2
  have Ay := improvementBox_sound hY Py huy hy.2
  have H := hI.minus (logTwoBox_sound.times (((Px.times Py).plus (Px.times Ay)).plus (Ax.times Py)))
  exact sub_nonneg.mp (of_nonneg_check H hc)

theorem rect_join_left {P : ℝ → ℝ → Prop} {p : Piece} {a b c : ℚ} {R : Region}
    (h : Rect P ⟨a,c,p⟩ R) (h' : Rect P ⟨c,b,p⟩ R) : Rect P ⟨a,b,p⟩ R := by
  intro x y hx hy
  rcases le_total x (c:ℝ) with H|H
  · exact h x y ⟨⟨hx.1.1,H⟩,hx.2⟩ hy
  · exact h' x y ⟨⟨H,hx.1.2⟩,hx.2⟩ hy

theorem rect_join_right {P : ℝ → ℝ → Prop} {p : Piece} {a b c : ℚ} {S : Region}
    (h : Rect P S ⟨a,c,p⟩) (h' : Rect P S ⟨c,b,p⟩) : Rect P S ⟨a,b,p⟩ := by
  intro x y hx hy
  rcases le_total y (c:ℝ) with H|H
  · exact h x y hx ⟨⟨hy.1.1,H⟩,hy.2⟩
  · exact h' x y hx ⟨⟨H,hy.1.2⟩,hy.2⟩

end Frankl.Numerics
