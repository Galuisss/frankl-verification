import Frankl.Family

/-! Exact correction of incidence counts by complements of missing patterns. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Closure under binary intersections. -/
def IntersectionClosed (H : Family α) : Prop :=
  ∀ ⦃S⦄, S ∈ H → ∀ ⦃T⦄, T ∈ H → S ∩ T ∈ H

/-- The rows obtained by complementing missing patterns inside a fixed ground set. -/
def complementRows (U : Finset α) (H : Family α) : Family α := H.image (U \ ·)

/-- Add the complements of the chosen missing patterns. -/
def corrected (F H : Family α) (U : Finset α) : Family α := F ∪ complementRows U H

theorem complement_injOn {U : Finset α} {H : Family α}
    (hH : ∀ S ∈ H, S ⊆ U) : Set.InjOn (U \ ·) (H : Set (Finset α)) := by
  intro S hS T hT h
  have h' := congrArg (U \ ·) h
  simpa only [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr (hH S hS),
    Finset.inter_eq_right.mpr (hH T hT)] using h'

@[simp] theorem complementRows_card {U : Finset α} {H : Family α}
    (hH : ∀ S ∈ H, S ⊆ U) : (complementRows U H).card = H.card := by
  exact Finset.card_image_of_injOn (complement_injOn hH)

theorem UnionClosed.corrected {F H : Family α} {U : Finset α}
    (hF : UnionClosed F) (hU : U ∈ F) (hFU : ∀ A ∈ F, A ⊆ U)
    (hH : IntersectionClosed H)
    (hcompat : ∀ A ∈ F, ∀ S ∈ H, Disjoint A S ∨ S ⊆ A) :
    UnionClosed (Frankl.corrected F H U) := by
  have mixed : ∀ A ∈ F, ∀ S ∈ H, A ∪ (U \ S) ∈ Frankl.corrected F H U := by
    intro A hA S hS
    obtain hd | hs := hcompat A hA S hS
    · have hasub : A ⊆ U \ S := by
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨hFU A hA hi,
          fun his => Finset.disjoint_left.mp hd hi his⟩
      rw [Finset.union_eq_right.mpr hasub]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)
    · have heq : A ∪ (U \ S) = U := by
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hi | ⟨hi, _⟩)
          · exact hFU A hA hi
          · exact hi
        · intro hi
          by_cases his : i ∈ S
          · exact Or.inl (hs his)
          · exact Or.inr ⟨hi, his⟩
      rw [heq]
      exact Finset.mem_union_left _ hU
  intro A hA B hB
  rcases Finset.mem_union.mp hA with hA | hA
  · rcases Finset.mem_union.mp hB with hB | hB
    · exact Finset.mem_union_left _ (hF hA hB)
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
      exact mixed A hA S hS
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_union.mp hB with hB | hB
    · rw [Finset.union_comm]
      exact mixed B hB S hS
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
      have heq : (U \ S) ∪ (U \ T) = U \ (S ∩ T) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [heq]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S ∩ T, hH hS hT, rfl⟩)

/-- Complementation turns the missing-pattern count into its complementary count. -/
theorem count_complementRows_add {U : Finset α} {H : Family α}
    (hH : ∀ S ∈ H, S ⊆ U) {i : α} (hi : i ∈ U) :
    count (complementRows U H) i + count H i = H.card := by
  have heq : (complementRows U H).filter (fun A => i ∈ A) =
      (H.filter fun S => i ∉ S).image (U \ ·) := by
    ext A
    constructor
    · intro hA
      obtain ⟨hA, hiA⟩ := Finset.mem_filter.mp hA
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_image.mpr ⟨S,
        Finset.mem_filter.mpr ⟨hS, (Finset.mem_sdiff.mp hiA).2⟩, rfl⟩
    · intro hA
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hS, his⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, hS, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hi, his⟩⟩

  unfold count
  rw [heq, Finset.card_image_of_injOn]
  · have h := Finset.card_filter_add_card_filter_not (s := H) (p := fun S => i ∈ S)
    omega
  · exact (complement_injOn hH).mono (Finset.filter_subset _ _)

/-- The intersection with the old rows is exactly the shared top row. -/
theorem inter_complementRows {F H : Family α} {U : Finset α}
    (hU : U ∈ F) (hempty : ∅ ∈ H)
    (hnew : ∀ S ∈ H, S ≠ ∅ → U \ S ∉ F) :
    F ∩ complementRows U H = {U} := by
  ext A
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hA, hC⟩
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hC
    have hs : S = ∅ := by
      by_contra hs
      exact hnew S hS hs hA
    simp [hs]
  · rintro rfl
    exact ⟨hU, Finset.mem_image.mpr ⟨∅, hempty, by simp⟩⟩

/-- Exact resulting row count. The empty missing pattern contributes the existing top row. -/
theorem corrected_card {F H : Family α} {U : Finset α}
    (hH : ∀ S ∈ H, S ⊆ U) (hU : U ∈ F) (hempty : ∅ ∈ H)
    (hnew : ∀ S ∈ H, S ≠ ∅ → U \ S ∉ F) :
    (corrected F H U).card + 1 = F.card + H.card := by
  have h := Finset.card_union_add_card_inter F (complementRows U H)
  rwa [inter_complementRows hU hempty hnew, Finset.card_singleton,
    complementRows_card hH] at h

/-- Exact incidence correction, before cancelling the target missing degree. -/
theorem corrected_count_add {F H : Family α} {U : Finset α}
    (hH : ∀ S ∈ H, S ⊆ U) (hU : U ∈ F) (hempty : ∅ ∈ H)
    (hnew : ∀ S ∈ H, S ≠ ∅ → U \ S ∉ F) {i : α} (hi : i ∈ U) :
    count (corrected F H U) i + count H i + 1 = count F i + H.card := by
  have h := count_union_add_count_inter F (complementRows U H) i
  have htop : count ({U} : Family α) i = 1 := by simp [count, Finset.filter_singleton, hi]
  rw [inter_complementRows hU hempty hnew, htop] at h
  have hc := count_complementRows_add hH hi
  change count (F ∪ complementRows U H) i + count H i + 1 = _
  omega

/-- Balancing the missing degrees gives exactly equal incidence counts. -/
theorem corrected_regular {F H : Family α} {U : Finset α} {a : ℕ}
    (hFU : ∀ A ∈ F, A ⊆ U) (hH : ∀ S ∈ H, S ⊆ U)
    (hU : U ∈ F) (hempty : ∅ ∈ H)
    (hnew : ∀ S ∈ H, S ≠ ∅ → U \ S ∉ F)
    (hdegrees : ∀ i ∈ U, count F i = a + count H i) :
    Regular (corrected F H U) := by
  have hsupport : support (corrected F H U) = U := by
    ext i
    constructor
    · intro hi
      obtain ⟨A, hA, hi⟩ := mem_support.mp hi
      rcases Finset.mem_union.mp hA with hA | hA
      · exact hFU A hA hi
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
        exact (Finset.mem_sdiff.mp hi).1
    · intro hi
      exact mem_support.mpr ⟨U, Finset.mem_union_left _ hU, hi⟩
  intro i hi j hj
  rw [hsupport] at hi hj
  have hci := corrected_count_add hH hU hempty hnew hi
  have hcj := corrected_count_add hH hU hempty hnew hj
  rw [hdegrees i hi] at hci
  rw [hdegrees j hj] at hcj
  omega

end Frankl
