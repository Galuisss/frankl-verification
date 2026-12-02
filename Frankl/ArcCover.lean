import Frankl.ArcOutside
import Frankl.PieceCover
import Frankl.ArcCells.Energy
import Frankl.MixedBoxes

namespace Frankl.Numerics
open Real Set Certificate
noncomputable section

def insideLower := Region.mk (57/100) (67/100) .circle
def insideUpper := Region.mk (67/100) (139/200) .baseline
def outsideZero := Region.mk (1/4096) (2/5) .baseline
def outsideMiddle := Region.mk (1/2) (57/100) .circle
def outsideUpper := Region.mk (139/200) 1 .baseline

theorem arc_member_cover {x : ℝ} (hx : x ∈ arcBand) : insideLower.Valid x ∨ insideUpper.Valid x := by
  by_cases h : x ≤ 67/100
  · left
    have hb : x ∈ Icc (2/5:ℝ) (67/100) := ⟨by linarith [hx.1],h⟩
    rcases calibrated_band_cover hb with hl|hc
    · have H := hl.1.2; norm_num [linearRegion] at H; linarith [hx.1]
    · exact ⟨⟨by simpa [insideLower] using hx.1,by simpa [insideLower] using h⟩,hc.2⟩
  · right
    exact ⟨⟨by simpa [insideUpper] using (le_of_not_ge h),by simpa [insideUpper] using hx.2⟩,
      baseline_match (.inr (lt_of_not_ge h))⟩

theorem arc_complement_cover {y : ℝ} (hy : y ∉ arcBand) (hl : 1/4096 ≤ y) (hr : y ≤ 1) :
    outsideZero.Valid y ∨ linearRegion.Valid y ∨ outsideMiddle.Valid y ∨ outsideUpper.Valid y := by
  by_cases h : y < 2/5
  · exact .inl ⟨⟨by simpa [outsideZero] using hl,by simpa [outsideZero] using h.le⟩,baseline_match (.inl h)⟩
  by_cases h' : y ≤ 67/100
  · rcases calibrated_band_cover (x:=y) ⟨le_of_not_gt h,h'⟩ with B|B
    · exact .inr (.inl B)
    · have hu : y < 57/100 := lt_of_not_ge (fun hg => hy ⟨hg,by linarith⟩)
      exact .inr (.inr (.inl ⟨⟨B.1.1,by simpa [outsideMiddle] using hu.le⟩,B.2⟩))
  · have hu : 139/200 < y := lt_of_not_ge (fun hg => hy ⟨by linarith,hg⟩)
    exact .inr (.inr (.inr ⟨⟨by simpa [outsideUpper] using hu.le,by simpa [outsideUpper] using hr⟩,
      baseline_match (.inr (lt_of_not_ge h'))⟩))

theorem arc_on_square {x y : ℝ} (hx : x ∈ arcBand) (hy : y ∈ arcBand) :
    (amplitude x^2+amplitude y^2)/2 ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y := by
  apply arc_square_of_ratio hx hy
  exact arc_energy_check x y (by simpa [Encloses,arcBand] using And.intro hx.1 hx.2)
    (by simpa [Encloses,arcBand] using And.intro hy.1 hy.2)

theorem arc_in_amplitude {x : ℝ} (hx : x ∈ arcBand) : amplitude x ≤ 13/100 := by
  rw [amplitude,if_pos hx]
  exact MCover x (by simpa [Encloses,arcBand] using And.intro hx.1 hx.2)

def MixedAt (x y : ℝ) := x ∈ arcBand → y ∉ arcBand → ArcAt x y

theorem arc_of_rectangles
    (hcal : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, CalibratedAt x y)
    (a₀ : Rect MixedAt insideLower outsideZero) (a₁ : Rect MixedAt insideLower linearRegion)
    (a₂ : Rect MixedAt insideLower outsideMiddle) (a₃ : Rect MixedAt insideLower outsideUpper)
    (b₀ : Rect MixedAt insideUpper outsideZero) (b₁ : Rect MixedAt insideUpper linearRegion)
    (b₂ : Rect MixedAt insideUpper outsideMiddle) (b₃ : Rect MixedAt insideUpper outsideUpper)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : ArcAt x y := by
  have mixed {u v : ℝ} (hu : u ∈ arcBand) (hv : v ∉ arcBand) (hv' : v ∈ Icc (0:ℝ) 1) :
      ArcAt u v := by
    by_cases H : v ≤ 1/4096
    · exact arc_endpoint_strip hu ⟨hv'.1,H⟩ (arc_in_amplitude hu)
    rcases arc_member_cover hu with U|U <;>
      rcases arc_complement_cover hv (le_of_not_ge H) hv'.2 with V|V|V|V
    all_goals first | exact a₀ _ _ U V hu hv | exact a₁ _ _ U V hu hv |
      exact a₂ _ _ U V hu hv | exact a₃ _ _ U V hu hv | exact b₀ _ _ U V hu hv |
      exact b₁ _ _ U V hu hv | exact b₂ _ _ U V hu hv | exact b₃ _ _ U V hu hv
  by_cases X : x ∈ arcBand
  · by_cases Y : y ∈ arcBand
    · exact (show amplitude x*amplitude y ≤ (amplitude x^2+amplitude y^2)/2 by
        nlinarith [sq_nonneg (amplitude x-amplitude y)]).trans (arc_on_square X Y)
    · exact mixed X Y hy
  · by_cases Y : y ∈ arcBand
    · have H := mixed Y X hx
      unfold ArcAt jointInput at *
      rw [deficit_symm y x,mul_comm (amplitude y) _,mul_comm y x,mul_comm (arcResponse y) _] at H
      exact H
    · exact arc_outside hx hy X Y (hcal x hx y hy)

end
end Frankl.Numerics
