import Frankl.AtomLeaf
import Frankl.CertificateActiveReplay
import Frankl.CertificateComponentCheck

namespace Frankl.Numerics
open Certificate Set

/-- A single feature is enclosed at every real point with the specified
response pieces. Different features can use different subdivisions. -/
def SpanFeatureComponent (owner : Fin 26161) (span : ℕ) (a b : ℚ) (j : Fin 11) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, Encloses a b x → Matches (spanPiece span) x →
    (arcSpan span ↔ x∈arcBand) →
    ((coarseLower owner j:ℚ):ℝ) ≤ features x j ∧ features x j ≤ ((coarseUpper owner j:ℚ):ℝ)

theorem spanFeatureComponent_join {owner : Fin 26161} {s : ℕ} {a m b : ℚ} {j : Fin 11}
    (hl : SpanFeatureComponent owner s a m j) (hr : SpanFeatureComponent owner s m b j) :
    SpanFeatureComponent owner s a b j := by
  intro x hx hI hm ha
  rcases le_total x (m:ℝ) with h|h
  · exact hl x hx ⟨hI.1,h⟩ hm ha
  · exact hr x hx ⟨h,hI.2⟩ hm ha

theorem spanFeature_of_components {owner : Fin 26161} {s : ℕ} {a b : ℚ}
    (h : ∀ j : Fin 11, SpanFeatureComponent owner s a b j) : SpanFeatureBounds owner s a b := by
  intro x hx hI hm ha j
  exact h j x hx hI hm ha

end Frankl.Numerics

namespace Frankl.CertificateFeature
open Certificate Numerics


theorem checkComponent_sound {useActive : Bool} {C : FeatureCache} {active : List ℕ}
    {s : ℕ} {a b lower upper : ℚ} {j : Fin 11} {x : ℝ}
    (hC : C.Valid s a b) (hA : useActive=true → ActiveValid s active)
    (hI : Encloses a b x) (hm : Matches (spanPiece s) x) (ha : arcSpan s ↔ x∈arcBand)
    (h : checkComponent useActive C active s a b j lower upper=true) :
    (lower:ℝ) ≤ features x j ∧ features x j ≤ (upper:ℝ) := by
  have H := Bool.and_eq_true_iff.mp h
  have hs := of_decide_eq_true H.1
  have harc : onArc s=true ↔ x∈arcBand := by
    simpa only [onArc,decide_eq_true_eq,arcSpan] using ha
  have hb : (componentBox useActive C active s a b j).Holds (features x j) := by
    cases useActive with
    | true => exact activeFeatureBoxes_sound hC (hA rfl) hs hI hm harc j
    | false =>
      change (cachedFeatureBoxes C s a b)[j.val]!.Holds _
      rw [cachedFeatureBoxes_eq hC]
      exact featureBoxes_sound hs hI hm harc j
  obtain ⟨_,hh⟩ := H
  cases he : componentBox useActive C active s a b j with
  | none => simp [he] at hh
  | some R =>
    rw [he] at hb hh
    have hv := of_decide_eq_true hh
    exact ⟨(Rat.cast_le.mpr hv.1).trans hb.1,hb.2.trans (Rat.cast_le.mpr hv.2)⟩

theorem checked_atom_component {u : Fin featureAtomCount} {s : ℕ} {a b : ℚ} {j : Fin 11}
    {useActive : Bool} {C : FeatureCache} {active : List ℕ}
    (hC : C.Valid s a b) (hA : useActive=true → ActiveValid s active)
    (h : checkComponent useActive C active s a b j (atomLower u j) (atomUpper u j)=true) :
    SpanFeatureComponent (atomOwner u) s a b j := by
  intro x _ hI hm ha
  exact checkComponent_sound hC hA hI hm ha h

end Frankl.CertificateFeature
