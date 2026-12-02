import Frankl.CertificateLateBoxes
import Frankl.FeatureBounds

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate Real
local infixl:65 " ⊞ " => Box.plus
local infixl:65 " ⊟ " => Box.minus
local infixl:70 " ⊠ " => Box.times
noncomputable section

/-- Every accepted evaluator component encloses the corresponding real feature. -/
theorem featureBoxes_sound {s : ℕ} {a b : ℚ} {x : ℝ}
    (hs : OnSpan s a b) (hx : Encloses a b x)
    (hp : Matches (calibratedPiece s) x) (harc : (onArc s = true) ↔ x ∈ arcBand) :
    ∀ j : Fin 11, (featureBoxes s a b)[j.val]!.Holds (features x j) := by
  have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨(Rat.cast_nonneg.mpr hs.2.1).trans hx.1,
    hx.2.trans (by exact_mod_cast hs.2.2.2.1)⟩
  have hspan : (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200 := by
    constructor
    · have HL := (Rat.cast_le (K := ℝ)).mpr hs.2.2.2.2.1
      have hl : (s:ℝ)/200 ≤ (a:ℝ) := by
        simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using HL
      exact hl.trans hx.1
    · have hr := (Rat.cast_le (K := ℝ)).mpr hs.2.2.2.2.2
      have hr' : (b:ℝ) ≤ ((s:ℝ)+1)/200 := by
        simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one] using hr
      exact hx.2.trans hr'
  have hX := holds_endpoints hx
  have hH := (hX.entropy hu).nonneg (binEntropy_nonneg hu.1 hu.2)
  have hφ := phiBox_sound hu (accurateDiagRange_sound hs.2.1 hs.2.2.2.1 hx)
  have hd := residualFeatureBox_sound hs.2.1 hs.2.2.2.1 hx hφ
  have hA := improvementBox_sound hX hφ hu hp
  have hB : (if onArc s then (arcGapBox a b).root else
      (phiBox (accurateDiagRange a b) ⊠ (residualFeatureBox a b (phiBox (accurateDiagRange a b)) ⊞
        point 2 ⊠ gainConstantBox ⊠ improvementBox (calibratedPiece s) (endpoints a b)
          (phiBox (accurateDiagRange a b)))).root).Holds (amplitude x) := by
    split_ifs with h
    · have hr := of_decide_eq_true h
      change 114 ≤ s ∧ s<139 at hr
      have hsl : (0:ℚ)<(s:ℚ)/200 := div_pos (by exact_mod_cast (show 0<s by omega)) (by norm_num)
      have hsr : (((s+1:ℕ):ℚ)/200)<1 := by
        rw [div_lt_one (by norm_num)]
        exact_mod_cast (show s+1<200 by omega)
      have H := (arcGapBox_sound (hsl.trans_le hs.2.2.2.2.1) (hs.2.2.2.2.2.trans_lt hsr) hx).root
      simpa only [amplitude,ite_eq_left (harc.mp h)] using H
    · have hnot : x ∉ arcBand := by intro hxJ; exact h (harc.mpr hxJ)
      have H := (hφ.times (hd.plus (((holds_point 2).times gainConstantBox_sound).times hA))).root
      simpa only [amplitude,ite_eq_right hnot,Rat.cast_ofNat] using H
  intro j
  fin_cases j
  · simpa [featureBoxes,features] using holds_point 1
  · simpa [featureBoxes,features] using hX
  · simpa [featureBoxes,features] using hH
  · simpa [featureBoxes,features] using hφ
  · simpa [featureBoxes,features] using hd
  · simpa [featureBoxes,features] using
      (earlyBox_sound hs.1 hX hu hspan).plus (holds_point 8)
  · simpa [featureBoxes,features] using
      (lateBox_sound hx hH).plus (holds_point 8)
  · simpa [featureBoxes,features] using hA
  · simpa [featureBoxes,features,pow_two] using hA.times hA
  · simpa [featureBoxes,features] using tableBox_sound hs.1 hX hu hspan
  · simpa [featureBoxes,features] using hB

theorem checkVector_sound {values : Array Box} {lower upper : Fin 11 → ℚ} {v : Fin 11 → ℝ}
    (hh : ∀ j : Fin 11, values[j.val]!.Holds (v j))
    (hc : checkVector values lower upper = true) :
    ∀ j : Fin 11, (lower j : ℝ) ≤ v j ∧ v j ≤ (upper j : ℝ) := by
  intro j
  have H := List.all_eq_true.mp hc j (List.mem_finRange j)
  have hj := hh j
  cases he : values[j.val]! with
  | none => simp [he] at H
  | some R =>
    rw [he] at H
    change decide (lower j ≤ R.lo ∧ R.hi ≤ upper j) = true at H
    have hb := of_decide_eq_true H
    rw [he] at hj
    exact ⟨(Rat.cast_le.mpr hb.1).trans hj.1,hj.2.trans (Rat.cast_le.mpr hb.2)⟩

/-- The executable feature check on an original span implies the real feature hull. -/
theorem checkFeatureBounds_span_sound {span : ℕ} {a b : ℚ} {x : ℝ} {lower upper : Fin 11 → ℚ}
    (hx : Encloses a b x) (hm : Numerics.Matches (Numerics.spanPiece span) x)
    (harc : Numerics.arcSpan span ↔ x ∈ arcBand)
    (hc : checkFeatureBounds span a b lower upper = true) :
    ∀ j : Fin 11, (lower j : ℝ) ≤ features x j ∧ features x j ≤ (upper j : ℝ) := by
  have H := Bool.and_eq_true_iff.mp hc
  have hs := of_decide_eq_true H.1
  apply checkVector_sound (featureBoxes_sound hs hx hm ?_) H.2
  simpa only [onArc,decide_eq_true_eq,Numerics.arcSpan] using harc

/-- The executable eleven-component check implies the real feature hull. -/
theorem checkFeatureBounds_sound {i : ℕ} {a b : ℚ} {x : ℝ} {lower upper : Fin 11 → ℚ}
    (hx : Encloses a b x) (hcompatible : Numerics.Compatible i x)
    (hc : checkFeatureBounds (i/768) a b lower upper = true) :
    ∀ j : Fin 11, (lower j : ℝ) ≤ features x j ∧ features x j ≤ (upper j : ℝ) := by
  exact checkFeatureBounds_span_sound hx hcompatible.2.1 hcompatible.2.2 hc

end
end Frankl.CertificateFeature
