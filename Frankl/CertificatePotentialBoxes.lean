import Frankl.CertificateFeatureEval
import Frankl.KnotPotential

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate Real
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times
noncomputable section

@[simp] theorem potentialRat_x (j : ℕ) : ((potentialRat j).1 : ℝ) = potentialX j := by
  simp [potentialRat,potentialX,potentialCoordinate]
@[simp] theorem potentialRat_f (j : ℕ) : ((potentialRat j).2.1 : ℝ) = potentialF j := by
  simp [potentialRat,potentialF]
@[simp] theorem potentialRat_k (j : ℕ) : ((potentialRat j).2.2 : ℝ) = potentialK j := by
  simp [potentialRat,potentialK]
@[simp] theorem tableRat_x (j : ℕ) : ((tableRat j).1 : ℝ) = nodeX j := by
  simp [tableRat,nodeX]
@[simp] theorem tableRat_t (j : ℕ) : ((tableRat j).2 : ℝ) = nodeT j := by
  simp [tableRat,nodeT]

theorem potentialIndex_brackets (s : ℕ) (hs : s<200) :
    potentialIndex s < 38 ∧
    (potentialRat (potentialIndex s)).1 ≤ (s:ℚ)/200 ∧
    ((s:ℚ)+1)/200 ≤ (potentialRat (potentialIndex s+1)).1 ∧
    (potentialRat (potentialIndex s)).1 < (potentialRat (potentialIndex s+1)).1 := by
  have H : ∀ s : Fin 200, potentialIndex s < 38 ∧
      (potentialRat (potentialIndex s)).1 ≤ (s:ℚ)/200 ∧
      ((s:ℚ)+1)/200 ≤ (potentialRat (potentialIndex s+1)).1 ∧
      (potentialRat (potentialIndex s)).1 < (potentialRat (potentialIndex s+1)).1 := by
    decide +kernel
  exact H ⟨s,hs⟩

theorem tableIndex_brackets (s : ℕ) (hs : s<200) :
    tableIndex s < 58 ∧
    (tableRat (tableIndex s)).1 ≤ (s:ℚ)/200 ∧
    ((s:ℚ)+1)/200 ≤ (tableRat (tableIndex s+1)).1 ∧
    (tableRat (tableIndex s)).1 < (tableRat (tableIndex s+1)).1 := by
  have H : ∀ s : Fin 200, tableIndex s < 58 ∧
      (tableRat (tableIndex s)).1 ≤ (s:ℚ)/200 ∧
      ((s:ℚ)+1)/200 ≤ (tableRat (tableIndex s+1)).1 ∧
      (tableRat (tableIndex s)).1 < (tableRat (tableIndex s+1)).1 := by
    decide +kernel
  exact H ⟨s,hs⟩

private theorem early_direct_sound {a b F G k l : ℚ} {X : Box} {x : ℝ}
    (hx : X.Holds x) :
    let V := (X ⊟ point a) ⊠ (point (b-a)).inverse
    let delta := G-F
    let curvature := (b-a)*(k-l)
    (point F ⊞ V ⊠ point delta ⊞ (V ⊠ (point 1 ⊟ V)) ⊠ point curvature).Holds
      ((F:ℝ)+((x-a)/(b-a))*(G-F)+((x-a)/(b-a))*(1-(x-a)/(b-a))*((b-a)*(k-l))) := by
  have hv := (hx.minus (holds_point a)).times (holds_point (b-a)).inverse
  have hh := ((holds_point F).plus (hv.times (holds_point (G-F)))).plus
    ((hv.times ((holds_point 1).minus hv)).times (holds_point ((b-a)*(k-l))))
  simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_one,div_eq_mul_inv] using hh

theorem earlyBox_sound {s : ℕ} (hs : s<200) {X : Box} {x : ℝ}
    (hx : X.Holds x) (hu : x ∈ Set.Icc (0:ℝ) 1)
    (hspan : (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200) :
    (earlyBox s X).Holds (earlyPotential x) := by
  let j := potentialIndex s
  obtain ⟨hj,hl,hr,hw⟩ := potentialIndex_brackets s hs
  have hl' : potentialX j ≤ (s:ℝ)/200 := by
    have H := (Rat.cast_le (K := ℝ)).mpr hl
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,potentialRat_x,tableRat_x,j] using H
  have hr' : ((s:ℝ)+1)/200 ≤ potentialX (j+1) := by
    have H := (Rat.cast_le (K := ℝ)).mpr hr
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,potentialRat_x,tableRat_x,j] using H
  have hw' : potentialX j < potentialX (j+1) := by
    have H := (Rat.cast_lt (K := ℝ)).mpr hw
    simpa only [potentialRat_x,tableRat_x,j] using H
  let v := (x-potentialX j)/(potentialX (j+1)-potentialX j)
  obtain ⟨hv,he⟩ := knot_parameter hw' ⟨hl'.trans hspan.1,hspan.2.trans hr'⟩
  rw [early_on_segment hu hj hv he]
  unfold earlyBox
  change Holds (let a := (potentialRat j).1; let F := (potentialRat j).2.1
    let k := (potentialRat j).2.2; let b := (potentialRat (j+1)).1
    let G := (potentialRat (j+1)).2.1; let l := (potentialRat (j+1)).2.2
    let V := (X ⊟ point a) ⊠ (point (b-a)).inverse
    let d := G-F; let c := (b-a)*(k-l)
    let direct := point F ⊞ V ⊠ point d ⊞ (V ⊠ (point 1 ⊟ V)) ⊠ point c
    match V with
    | none => direct
    | some R => direct.both (point (F+((R.lo+R.hi)/2)*d+((R.lo+R.hi)/2)*(1-(R.lo+R.hi)/2)*c) ⊞
      (V ⊟ point ((R.lo+R.hi)/2)) ⊠ (point d ⊞ point c ⊠ (point 1 ⊟ V ⊟ point ((R.lo+R.hi)/2))))) _
  let a := (potentialRat j).1
  let F := (potentialRat j).2.1
  let k := (potentialRat j).2.2
  let b := (potentialRat (j+1)).1
  let G := (potentialRat (j+1)).2.1
  let l := (potentialRat (j+1)).2.2
  have hid : potentialOn j v = (F:ℝ)+((x-a)/(b-a))*(G-F)+
      ((x-a)/(b-a))*(1-(x-a)/(b-a))*((b-a)*(k-l)) := by
    simp only [potentialOn,earlyValue,v,a,b,F,G,k,l,potentialRat_x,potentialRat_f,potentialRat_k]
    ring
  rw [hid]
  dsimp only
  split
  · exact early_direct_sound hx
  · rename_i R hR
    apply Holds.both (early_direct_sound hx)
    have hV := (hx.minus (holds_point a)).times (holds_point (b-a)).inverse
    let c := (R.lo+R.hi)/2
    have H := (holds_point (F+c*(G-F)+c*(1-c)*((b-a)*(k-l)))).plus
      ((hV.minus (holds_point c)).times
        ((holds_point (G-F)).plus ((holds_point ((b-a)*(k-l))).times
          (((holds_point 1).minus hV).minus (holds_point c)))))
    convert H using 1 <;> push_cast <;> ring

theorem tableBox_sound {s : ℕ} (hs : s<200) {X : Box} {x : ℝ}
    (hx : X.Holds x) (hu : x ∈ Set.Icc (0:ℝ) 1)
    (hspan : (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200) :
    (tableBox s X).Holds (tableAmplitude x) := by
  let j := tableIndex s
  obtain ⟨hj,hl,hr,hw⟩ := tableIndex_brackets s hs
  have hl' : nodeX j ≤ (s:ℝ)/200 := by
    have H := (Rat.cast_le (K := ℝ)).mpr hl
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,potentialRat_x,tableRat_x,j] using H
  have hr' : ((s:ℝ)+1)/200 ≤ nodeX (j+1) := by
    have H := (Rat.cast_le (K := ℝ)).mpr hr
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,potentialRat_x,tableRat_x,j] using H
  have hw' : nodeX j < nodeX (j+1) := by
    have H := (Rat.cast_lt (K := ℝ)).mpr hw
    simpa only [potentialRat_x,tableRat_x,j] using H
  obtain ⟨hv,he⟩ := knot_parameter hw' ⟨hl'.trans hspan.1,hspan.2.trans hr'⟩
  rw [table_on_segment hu hj hv he]
  have hV := (hx.minus (holds_point (tableRat j).1)).times
    (holds_point ((tableRat (j+1)).1-(tableRat j).1)).inverse
  have H := (holds_point (tableRat j).2).plus
    (hV.times (holds_point ((tableRat (j+1)).2-(tableRat j).2)))
  convert H using 1 <;> simp only [tableBox,j,blend,Rat.cast_sub,tableRat_x,tableRat_t,div_eq_mul_inv] <;> ring

end
end Frankl.CertificateFeature
