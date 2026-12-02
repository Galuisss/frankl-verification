import Frankl.RegularPatterns

/-! Reimer's coordinate-raising map and its union-stability invariant. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Closure of the current family under unions with members of the original family. -/
def UnionStable (H F : Family α) : Prop := ∀ ⦃C⦄, C ∈ H → ∀ ⦃A⦄, A ∈ F → C ∪ A ∈ H

/-- The current family is upward closed in one coordinate. -/
def UpIn (H : Family α) (i : α) : Prop := ∀ ⦃C⦄, C ∈ H → insert i C ∈ H

/-- Raise a row exactly when its upper neighbour is missing. -/
def raiseRow (H : Family α) (i : α) (C : Finset α) : Finset α :=
  if insert i C ∈ H then C else insert i C

def raised (H : Family α) (i : α) : Family α := H.image (raiseRow H i)

theorem subset_raiseRow (H : Family α) (i : α) (C : Finset α) : C ⊆ raiseRow H i C := by
  unfold raiseRow
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _

theorem raiseRow_subset_insert (H : Family α) (i : α) (C : Finset α) :
    raiseRow H i C ⊆ insert i C := by
  unfold raiseRow
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

theorem raiseRow_injOn (H : Family α) (i : α) :
    Set.InjOn (raiseRow H i) (H : Set (Finset α)) := by
  intro C hC D hD h
  change C ∈ H at hC
  change D ∈ H at hD
  by_cases hc : insert i C ∈ H <;> by_cases hd : insert i D ∈ H
  · simpa only [raiseRow, ite_eq_left hc, ite_eq_left hd] using h
  · have heq : C = insert i D := by simpa only [raiseRow, ite_eq_left hc, ite_eq_right hd] using h
    exact False.elim (hd (heq ▸ hC))
  · have heq : insert i C = D := by simpa only [raiseRow, ite_eq_right hc, ite_eq_left hd] using h
    exact False.elim (hc (heq ▸ hD))
  · have hci : i ∉ C := by
      intro hi
      exact hc (by simpa only [Finset.insert_eq_of_mem hi] using hC)
    have hdi : i ∉ D := by
      intro hi
      exact hd (by simpa only [Finset.insert_eq_of_mem hi] using hD)
    have heq : insert i C = insert i D := by simpa only [raiseRow, ite_eq_right hc, ite_eq_right hd] using h
    have h' := congrArg (fun S => S.erase i) heq
    simpa only [Finset.erase_insert hci, Finset.erase_insert hdi] using h'

@[simp] theorem raised_card (H : Family α) (i : α) : (raised H i).card = H.card :=
  Finset.card_image_of_injOn (raiseRow_injOn H i)

theorem mem_raised_of_upper {H : Family α} {i : α} {C : Finset α}
    (hC : C ∈ H) (hc : insert i C ∈ H) : C ∈ raised H i := by
  exact Finset.mem_image.mpr ⟨C, hC, by simp only [raiseRow, ite_eq_left hc]⟩

/-- Every old row's upper neighbour is in the raised family. -/
theorem insert_mem_raised {H : Family α} {i : α} {C : Finset α} (hC : C ∈ H) :
    insert i C ∈ raised H i := by
  by_cases hc : insert i C ∈ H
  · apply mem_raised_of_upper hc
    simpa only [Finset.insert_idem] using hc
  · exact Finset.mem_image.mpr ⟨C, hC, by simp only [raiseRow, ite_eq_right hc]⟩

theorem raised_upIn (H : Family α) (i : α) : UpIn (raised H i) i := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
  by_cases hd : insert i D ∈ H
  · simpa only [raiseRow, ite_eq_left hd] using insert_mem_raised hD
  · simpa only [raiseRow, ite_eq_right hd, Finset.insert_idem] using insert_mem_raised hD

/-- Raising preserves upward closure in every previously processed coordinate. -/
theorem UpIn.raised {H : Family α} {j : α} (hH : UpIn H j) (i : α) : UpIn (Frankl.raised H i) j := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
  have hDj : insert j D ∈ H := hH hD
  by_cases hd : insert i D ∈ H
  · have hupper : insert i (insert j D) ∈ H := by
      simpa only [Finset.insert_comm] using hH hd
    simpa only [raiseRow, ite_eq_left hd] using mem_raised_of_upper hDj hupper
  · have h := insert_mem_raised (i := i) hDj
    simpa only [raiseRow, ite_eq_right hd, Finset.insert_comm] using h

/-- The union-stability invariant survives each raise. -/
theorem UnionStable.raised {H F : Family α} (hH : UnionStable H F) (i : α) :
    UnionStable (Frankl.raised H i) F := by
  intro C hC A hA
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
  have hDA : D ∪ A ∈ H := hH hD hA
  by_cases hd : insert i D ∈ H
  · have hupper : insert i (D ∪ A) ∈ H := by
      simpa only [Finset.insert_union] using hH hd hA
    simpa only [raiseRow, ite_eq_left hd] using mem_raised_of_upper hDA hupper
  · simpa only [raiseRow, ite_eq_right hd, Finset.insert_union] using insert_mem_raised (i := i) hDA

/-- A raise cannot add the last missing bit of any original member. -/
theorem UnionStable.subset_raiseRow_iff {H F : Family α} (hH : UnionStable H F)
    {C A : Finset α} (hC : C ∈ H) (hA : A ∈ F) (i : α) :
    A ⊆ raiseRow H i C ↔ A ⊆ C := by
  constructor
  · intro hsub
    by_cases hc : insert i C ∈ H
    · simpa only [raiseRow, ite_eq_left hc] using hsub
    · have hsub : A ⊆ insert i C := by simpa only [raiseRow, ite_eq_right hc] using hsub
      intro a ha
      by_contra haC
      have hai : a = i := (Finset.mem_insert.mp (hsub ha)).resolve_right haC
      have hiA : i ∈ A := hai ▸ ha
      have heq : C ∪ A = insert i C := by
        apply Finset.Subset.antisymm
        · exact Finset.union_subset (Finset.subset_insert _ _) hsub
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact Finset.mem_union_right _ hiA
          · exact Finset.mem_union_left _ hb
      exact hc (heq ▸ hH hC hA)
  · intro hsub
    exact hsub.trans (subset_raiseRow H i C)

end Frankl
