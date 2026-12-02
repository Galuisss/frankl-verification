import Frankl.CertificateFeatureSound
import Frankl.CertificateComponentCheck
import Frankl.CertificateLateSubset

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate Real
local infixl:65 " ⊞ " => Box.plus
local infixl:70 " ⊠ " => Box.times
noncomputable section


private theorem activeFeatureBoxes_other (C : FeatureCache) (active : List ℕ) (s : ℕ) (a b : ℚ)
    (j : Fin 11) (hj : j≠6) :
    (activeFeatureBoxes C active s a b)[j.val]! = (cachedFeatureBoxes C s a b)[j.val]! := by
  fin_cases j <;> simp_all [activeFeatureBoxes,cachedFeatureBoxes]

theorem activeFeatureBoxes_sound {C : FeatureCache} {active : List ℕ} {s : ℕ} {a b : ℚ} {x : ℝ}
    (hC : C.Valid s a b) (hA : ActiveValid s active) (hs : OnSpan s a b) (hx : Encloses a b x)
    (hp : Matches (calibratedPiece s) x) (harc : (onArc s=true) ↔ x ∈ arcBand) :
    ∀ j : Fin 11, (activeFeatureBoxes C active s a b)[j.val]!.Holds (features x j) := by
  intro j
  by_cases hj : j=6
  · subst j
    have hh : C.H.Holds (binEntropy x) := by
      rw [hC.1]
      have hu : x ∈ Set.Icc (0:ℝ) 1 :=
        ⟨(Rat.cast_nonneg.mpr hs.2.1).trans hx.1,hx.2.trans (by exact_mod_cast hs.2.2.2.1)⟩
      exact ((holds_endpoints hx).entropy hu).nonneg (binEntropy_nonneg hu.1 hu.2)
    have hl := (Rat.cast_le (K:=ℝ)).mpr hs.2.2.2.2.1
    have hr := (Rat.cast_le (K:=ℝ)).mpr hs.2.2.2.2.2
    have hspan : (s:ℝ)/200 ≤ x ∧ x ≤ ((s:ℝ)+1)/200 := by
      constructor
      · exact (show (s:ℝ)/200 ≤ (a:ℝ) from by
          simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hl).trans hx.1
      · exact hx.2.trans (show (b:ℝ) ≤ ((s:ℝ)+1)/200 from by
          simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,
            Nat.cast_add,Nat.cast_one] using hr)
    have H := activeLateBox_sound hA hx hspan hh
    rw [←hC.2.1,←hC.2.2.1] at H
    simpa [activeFeatureBoxes,features] using H.plus (holds_point 8)
  · rw [activeFeatureBoxes_other C active s a b j hj,cachedFeatureBoxes_eq hC]
    exact featureBoxes_sound hs hx hp harc j

def checkActiveFeatureBounds (C : FeatureCache) (active : List ℕ) (s : ℕ) (a b : ℚ)
    (lower upper : Fin 11 → ℚ) : Bool :=
  decide (OnSpan s a b) && checkVector (activeFeatureBoxes C active s a b) lower upper

/-- Active replay proves the same real feature conclusion as the full checker. -/
theorem checkActiveFeatureBounds_sound {C : FeatureCache} {active : List ℕ} {span : ℕ}
    {a b : ℚ} {x : ℝ} {lower upper : Fin 11 → ℚ}
    (hC : C.Valid span a b) (hA : ActiveValid span active)
    (hx : Encloses a b x) (hm : Matches (spanPiece span) x) (harc : arcSpan span ↔ x∈arcBand)
    (hcheck : checkActiveFeatureBounds C active span a b lower upper=true) :
    ∀ j : Fin 11, (lower j:ℝ) ≤ features x j ∧ features x j ≤ (upper j:ℝ) := by
  have H := Bool.and_eq_true_iff.mp hcheck
  apply checkVector_sound (activeFeatureBoxes_sound hC hA (of_decide_eq_true H.1) hx hm ?_) H.2
  simpa only [onArc,decide_eq_true_eq,arcSpan] using harc

end
end Frankl.CertificateFeature
