import Frankl.FeatureBounds

namespace Frankl.Numerics
open Certificate Set

/-- Points in the selected fine cell belong to each larger interval containing
its integer index. Closed endpoints use the response selected by Compatible. -/
theorem fine_to_interval {a b i : ℕ} {x : ℝ} (ha : a ≤ i) (hb : i < b)
    (hx : Compatible i x) : Encloses (fineBoundary a) (fineBoundary b) x := by
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr (fineBoundary_mono ha)).trans hx.1.1,
    hx.1.2.trans ((Rat.cast_le (K:=ℝ)).mpr (fineBoundary_mono (show i+1≤b by omega)))⟩

theorem common_span {a b i : ℕ} (hspan : b ≤ (a/768+1)*768) (ha : a ≤ i) (hb : i < b) :
    i / 768 = a / 768 := by omega

/-- A replay leaf retains the true formula for the original fine span. -/
def SpanFeatureBounds (owner : Fin 26161) (span : ℕ) (l u : ℚ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, Encloses l u x → Matches (spanPiece span) x →
    (arcSpan span ↔ x∈arcBand) → ∀ j : Fin 11,
      ((coarseLower owner j:ℚ):ℝ) ≤ features x j ∧
      features x j ≤ ((coarseUpper owner j:ℚ):ℝ)

theorem spanFeature_join {owner : Fin 26161} {s : ℕ} {a c b : ℚ}
    (left : SpanFeatureBounds owner s a c) (right : SpanFeatureBounds owner s c b) :
    SpanFeatureBounds owner s a b := by
  intro x hx hI hm hA j
  rcases le_total x (c:ℝ) with h|h
  · exact left x hx ⟨hI.1,h⟩ hm hA j
  · exact right x hx ⟨h,hI.2⟩ hm hA j

theorem coarseFeatureBounds_of_atoms {ι : Type*} (first last : ι → ℕ) (owner : ι → Fin 26161)
    (hspan : ∀ a, last a ≤ (first a/768+1)*768)
    (hselect : ∀ b : Fin 26161, ∀ i : ℕ, coarseFirst b ≤ i → i < coarseEnd b →
      ∃ a, first a ≤ i ∧ i < last a ∧ ∀ j : Fin 11,
        coarseLower b j ≤ coarseLower (owner a) j ∧ coarseUpper (owner a) j ≤ coarseUpper b j)
    (hreplay : ∀ a, SpanFeatureBounds (owner a) (first a/768) (fineBoundary (first a)) (fineBoundary (last a))) :
    CoarseFeatureBounds := by
  intro b i _ hl hr x hx hcompat j
  obtain ⟨a,ha,hb,hh⟩ := hselect b i hl hr
  have eqn := common_span (hspan a) ha hb
  have H := hreplay a x hx (fine_to_interval ha hb hcompat) (eqn ▸ hcompat.2.1) (eqn ▸ hcompat.2.2) j
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr (hh j).1).trans H.1,H.2.trans ((Rat.cast_le (K:=ℝ)).mpr (hh j).2)⟩

end Frankl.Numerics
