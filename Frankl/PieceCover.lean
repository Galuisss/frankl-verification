import Frankl.SmallStrip
import Frankl.CalibratedBoxes

namespace Frankl.Numerics
open Real Set Certificate
noncomputable section

def lowOff := Region.mk (1/1024) (2/5) .baseline
def linearRegion := Region.mk (2/5) (1/2) .linear
def circleRegion := Region.mk (1/2) (67/100) .circle
def highOff := Region.mk (67/100) 1 .baseline

theorem region_valid {R : Region} {x : ℝ} (hl : (R.lo:ℝ)≤x) (hu : x≤(R.hi:ℝ))
    (hm : Matches R.piece x) : R.Valid x := ⟨⟨hl,hu⟩,hm⟩

theorem calibrated_off {x : ℝ} (h : x < 2/5 ∨ 67/100 < x) : calibratedResponse x = baseResponse x := by
  rcases h with H|H <;> unfold calibratedResponse <;>
    rw [if_neg (show ¬(2/5≤x ∧ x≤1/2) by rintro ⟨a,b⟩; linarith),
      if_neg (show ¬(1/2<x ∧ x≤67/100) by rintro ⟨a,b⟩; linarith)]

theorem baseline_match {x : ℝ} (h : x < 2/5 ∨ 67/100<x) : Matches .baseline x :=
  ⟨(calibrated_off h).symm,by intro h; contradiction⟩

theorem calibrated_band_cover {x : ℝ} (hx : x ∈ Icc (2/5:ℝ) (67/100)) :
    linearRegion.Valid x ∨ circleRegion.Valid x := by
  by_cases h : x≤1/2
  · left
    apply region_valid (by simpa [linearRegion] using hx.1) (by simpa [linearRegion] using h)
    exact ⟨(show calibratedResponse x=x from if_pos ⟨hx.1,h⟩).symm,by intro e; contradiction⟩
  · right
    apply region_valid (by simpa [circleRegion] using (le_of_not_ge h)) (by simpa [circleRegion] using hx.2)
    have he : calibratedResponse x = circleResponse x := by
      unfold calibratedResponse
      rw [if_neg (show ¬(2/5≤x∧x≤1/2) by tauto),if_pos ⟨lt_of_not_ge h,hx.2⟩]
    exact ⟨he.symm,fun _ => ⟨le_of_not_ge h,by linarith [hx.2]⟩⟩

theorem calibrated_strip_cover {y : ℝ} (hl : 1/1024≤y) (hr : y≤1) :
    lowOff.Valid y ∨ linearRegion.Valid y ∨ circleRegion.Valid y ∨ highOff.Valid y := by
  by_cases h : y<2/5
  · exact Or.inl (region_valid (by simpa [lowOff] using hl) (by simpa [lowOff] using h.le) (baseline_match (.inl h)))
  by_cases h' : 67/100<y
  · exact Or.inr (.inr (.inr (region_valid (by simpa [highOff] using h'.le) (by simpa [highOff] using hr) (baseline_match (.inr h')))))
  rcases calibrated_band_cover (x:=y) ⟨le_of_not_gt h,le_of_not_gt h'⟩ with H|H
  · exact .inr (.inl H)
  · exact .inr (.inr (.inl H))

theorem improvement_off {x : ℝ} (h : x<2/5 ∨ 67/100<x) : improvement x=0 := by
  simp [improvement, jointInput, calibrated_off h, diagonalInput, phi, sq]

theorem calibrated_symm {x y : ℝ} (h : CalibratedAt x y) : CalibratedAt y x := by
  unfold CalibratedAt jointInput at *
  convert h using 1 <;> ring_nf

theorem calibrated_of_rectangles
    (l₀ : Rect CalibratedAt linearRegion lowOff) (l₁ : Rect CalibratedAt linearRegion linearRegion)
    (l₂ : Rect CalibratedAt linearRegion circleRegion) (l₃ : Rect CalibratedAt linearRegion highOff)
    (c₀ : Rect CalibratedAt circleRegion lowOff) (c₁ : Rect CalibratedAt circleRegion linearRegion)
    (c₂ : Rect CalibratedAt circleRegion circleRegion) (c₃ : Rect CalibratedAt circleRegion highOff)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : CalibratedAt x y := by
  have band {u v : ℝ} (hu : u ∈ Icc (2/5:ℝ) (67/100)) (hv : v ∈ Icc (0:ℝ) 1) : CalibratedAt u v := by
    by_cases H : v ≤ 1/1024
    · exact calibrated_small (by constructor <;> linarith [hu.1,hu.2]) ⟨hv.1,H⟩
    rcases calibrated_band_cover hu with U|U <;>
      rcases calibrated_strip_cover (le_of_not_ge H) hv.2 with V|V|V|V
    all_goals first | exact l₀ _ _ U V | exact l₁ _ _ U V | exact l₂ _ _ U V | exact l₃ _ _ U V |
      exact c₀ _ _ U V | exact c₁ _ _ U V | exact c₂ _ _ U V | exact c₃ _ _ U V
  by_cases X : x ∈ Icc (2/5:ℝ) (67/100)
  · exact band X hy
  by_cases Y : y ∈ Icc (2/5:ℝ) (67/100)
  · exact calibrated_symm (band Y hx)
  have off {u : ℝ} (h : u ∉ Icc (2/5:ℝ) (67/100)) : u<2/5 ∨ 67/100<u := by
    by_cases h' : u<2/5
    · exact Or.inl h'
    · exact Or.inr (lt_of_not_ge (fun k => h ⟨le_of_not_gt h',k⟩))
  unfold CalibratedAt
  have h := baseline_product hx hy
  simpa only [jointInput,calibrated_off (off X),calibrated_off (off Y),improvement_off (off X),
    improvement_off (off Y),mul_zero,zero_mul,add_zero,mul_assoc] using h

end
end Frankl.Numerics
