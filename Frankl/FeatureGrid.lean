import Frankl.LocalBoxes
import Frankl.CertificateCoarseBoxes

namespace Frankl.Numerics
open Certificate Set

def spanPiece (s : ℕ) : Piece :=
  if 80 ≤ s ∧ s < 100 then .linear else if 100 ≤ s ∧ s < 134 then .circle else .baseline

def arcSpan (s : ℕ) := 114 ≤ s ∧ s < 139

def Compatible (i : ℕ) (x : ℝ) : Prop :=
  Encloses (fineBoundary i) (fineBoundary (i+1)) x ∧
  Matches (spanPiece (i/768)) x ∧ (arcSpan (i/768) ↔ x ∈ arcBand)

@[simp] theorem fineBoundary_start (s : ℕ) : fineBoundary (s*768) = (s:ℚ)/200 := by simp [fineBoundary]

/-- The graded grid is monotone, including the joins between adjacent spans. -/
theorem fineBoundary_mono : Monotone fineBoundary := by
  apply monotone_nat_of_le_succ
  intro i
  let y : ℚ := (i%768:ℕ)/768
  let v : ℚ := ((i+1)%768:ℕ)/768
  have hy0 : 0≤y := by dsimp [y]; positivity
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hy1 : y≤1 := by dsimp [y]; rw [div_le_one (by norm_num)]; exact_mod_cast (show i%768≤768 by omega)
  have hv1 : v≤1 := by dsimp [v]; rw [div_le_one (by norm_num)]; exact_mod_cast (show (i+1)%768≤768 by omega)
  have inc {u w : ℚ} (hu : 0≤u) (huw : u≤w) (hw : w≤1) :
      u*u*(3-2*u) ≤ w*w*(3-2*w) := by
    have hw' := hu.trans huw
    have hu' := huw.trans hw
    have H : 0 ≤ 3*(u+w)-2*(u^2+u*w+w^2) := by
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hu'), mul_nonneg hw' (sub_nonneg.mpr hw),
        mul_nonneg hw' (sub_nonneg.mpr hu'),mul_nonneg hu (sub_nonneg.mpr hw)]
    nlinarith [mul_nonneg (sub_nonneg.mpr huw) H]
  change ((↑(i/768):ℚ)+y*y*(3-2*y))/200 ≤ ((↑((i+1)/768):ℚ)+v*v*(3-2*v))/200
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases h : i/768 = (i+1)/768
  · rw [h]; apply add_le_add_right
    apply inc hy0 _ hv1
    dsimp [y,v]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show i%768 ≤ (i+1)%768 by omega)) (by norm_num)
  · have hh : ((i/768:ℕ):ℚ)+1 ≤ ((i+1)/768:ℕ) := by exact_mod_cast (show i/768+1 ≤ (i+1)/768 by omega)
    have hx := inc hy0 hy1 (le_rfl : (1:ℚ)≤1)
    have hv := inc (le_rfl : (0:ℚ)≤0) hv0 hv1
    nlinarith

private theorem grid_block {lo hi : ℕ} (h : lo<hi) {x : ℝ}
    (hl : (lo:ℝ)/200 ≤ x) (hr : x ≤ (hi:ℝ)/200) :
    ∃ i, lo ≤ i/768 ∧ i/768 < hi ∧ Encloses (fineBoundary i) (fineBoundary (i+1)) x := by
  let start := lo*768
  let n := (hi-lo)*768
  have hn : 0<n := by dsimp [n]; omega
  have hend : start+n=hi*768 := by dsimp [n,start]; omega
  have hleft : (fun j : ℕ => (fineBoundary (start+j):ℝ)) 0 ≤ x := by simpa [start] using hl
  have hright : x ≤ (fun j : ℕ => (fineBoundary (start+j):ℝ)) n := by simpa [hend] using hr
  obtain ⟨j,hj,ha,hb⟩ := exists_bracketing_nodes (fun j => (fineBoundary (start+j):ℝ)) hn hleft hright
  exact ⟨start+j, by dsimp [start]; omega,by omega,ha,by simpa [Nat.add_assoc] using hb⟩

/-- Every input has a compatible cell, including a choice of the correct
one-sided formula at each jump in the calibrated response and the arc amplitude. -/
theorem exists_compatible {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i < 153600, Compatible i x := by
  have package {a b : ℕ} (hab : a<b) (hu : b≤200)
      (hl : (a:ℝ)/200 ≤ x) (hr : x ≤ (b:ℝ)/200)
      (H : ∀ s, a≤s → s<b → Matches (spanPiece s) x ∧ (arcSpan s ↔ x ∈ arcBand)) :
      ∃ i<153600, Compatible i x := by
    obtain ⟨i,hs,hs',hI⟩ := grid_block hab hl hr
    exact ⟨i,by omega,hI,H _ hs hs'⟩
  by_cases h₁ : x < 2/5
  · apply package (a:=0) (b:=80) (by decide) (by decide) (by simpa using hx.1) (by norm_num; linarith)
    intro s hs ht
    simp [spanPiece,arcSpan,Matches,Piece.response,calibratedResponse,arcBand,
      show ¬80≤s by omega,show ¬100≤s by omega,show ¬114≤s by omega,
      show ¬2/5≤x by linarith,show ¬(2:ℝ)⁻¹<x by linarith, show ¬57/100≤x by linarith]
  by_cases h₂ : x ≤ 1/2
  · apply package (a:=80) (b:=100) (by decide) (by decide) (by norm_num; linarith) (by norm_num at *; linarith)
    intro s hs ht
    have H : calibratedResponse x=x := if_pos ⟨le_of_not_gt h₁,h₂⟩
    simp [spanPiece,arcSpan,Matches,Piece.response,H,arcBand,hs,ht,show ¬114≤s by omega,
      show ¬57/100≤x by linarith]
  have hc (h : x≤67/100) : calibratedResponse x = circleResponse x := by
    unfold calibratedResponse
    rw [if_neg (show ¬(2/5 ≤ x ∧ x ≤ 1/2) by tauto),if_pos ⟨lt_of_not_ge h₂,h⟩]
  by_cases h₃ : x < 57/100
  · apply package (a:=100) (b:=114) (by decide) (by decide) (by norm_num at *; linarith) (by norm_num; linarith)
    intro s hs ht
    simp [spanPiece,arcSpan,Matches,Piece.response,arcBand,hs,show ¬s<100 by omega,show s<134 by omega,
      show ¬114≤s by omega,hc (by linarith),show ¬57/100≤x by linarith]
    exact ⟨by linarith,by linarith⟩
  by_cases h₄ : x ≤ 67/100
  · apply package (a:=114) (b:=134) (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    intro s hs ht
    simp [spanPiece,arcSpan,Matches,Piece.response,arcBand,hs,ht,hc h₄,show ¬s<100 by omega,
      show 100≤s by omega,show s<139 by omega,show 57/100≤x by linarith,show x≤139/200 by linarith]
    linarith
  have hoff : calibratedResponse x = baseResponse x := by
    unfold calibratedResponse
    rw [if_neg (show ¬(2/5≤x ∧ x≤1/2) by tauto),if_neg (show ¬(1/2<x ∧ x≤67/100) by tauto)]
  by_cases h₅ : x ≤ 139/200
  · apply package (a:=134) (b:=139) (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    intro s hs ht
    simp [spanPiece,arcSpan,Matches,Piece.response,arcBand,ht,hoff,show ¬s<100 by omega,
      show ¬s<134 by omega,show 114≤s by omega,show 57/100≤x by linarith,h₅]
  · apply package (a:=139) (b:=200) (by decide) (by decide) (by norm_num; linarith) (by simpa using hx.2)
    intro s hs ht
    simp [spanPiece,arcSpan,Matches,Piece.response,arcBand,hoff,show ¬s<100 by omega,
      show ¬s<134 by omega,show ¬s<139 by omega,h₅]

end Frankl.Numerics
