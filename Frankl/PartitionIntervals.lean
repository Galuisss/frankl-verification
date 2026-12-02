import Frankl.PartitionRaising

/-! Iterated raising gives an upset and pairwise disjoint intervals. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

def raiseAlong (H : Family α) : List α → Family α
  | [] => H
  | i :: is => raiseAlong (raised H i) is

def liftAlong (H : Family α) : List α → Finset α → Finset α
  | [], C => C
  | i :: is, C => liftAlong (raised H i) is (raiseRow H i C)

theorem liftAlong_mem {H : Family α} (is : List α) {C : Finset α} (hC : C ∈ H) :
    liftAlong H is C ∈ raiseAlong H is := by
  induction is generalizing H C with
  | nil => exact hC
  | cons i is ih => exact ih (Finset.mem_image.mpr ⟨C, hC, rfl⟩)

theorem raiseAlong_image (H : Family α) (is : List α) :
    raiseAlong H is = H.image (liftAlong H is) := by
  induction is generalizing H with
  | nil => simp [raiseAlong, liftAlong]
  | cons i is ih =>
    rw [raiseAlong, ih, raised, Finset.image_image]
    rfl

theorem liftAlong_injOn (H : Family α) (is : List α) :
    Set.InjOn (liftAlong H is) (H : Set (Finset α)) := by
  induction is generalizing H with
  | nil => exact fun _ _ _ _ h => h
  | cons i is ih =>
    intro C hC D hD h
    apply raiseRow_injOn H i hC hD
    exact ih (H := raised H i) (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
      (Finset.mem_image.mpr ⟨D, hD, rfl⟩) h

@[simp] theorem raiseAlong_card (H : Family α) (is : List α) : (raiseAlong H is).card = H.card := by
  rw [raiseAlong_image]
  exact Finset.card_image_of_injOn (liftAlong_injOn H is)

theorem subset_liftAlong {H : Family α} (is : List α) {C : Finset α} (hC : C ∈ H) :
    C ⊆ liftAlong H is C := by
  induction is generalizing H C with
  | nil => exact Finset.Subset.rfl
  | cons i is ih =>
    exact (subset_raiseRow H i C).trans (ih (Finset.mem_image.mpr ⟨C, hC, rfl⟩))

theorem UnionStable.raiseAlong {H F : Family α} (hH : UnionStable H F) (is : List α) :
    UnionStable (Frankl.raiseAlong H is) F := by
  induction is generalizing H with
  | nil => exact hH
  | cons i is ih => exact ih (hH.raised i)

theorem UnionStable.subset_liftAlong_iff {H F : Family α} (hH : UnionStable H F)
    (is : List α) {C A : Finset α} (hC : C ∈ H) (hA : A ∈ F) :
    A ⊆ liftAlong H is C ↔ A ⊆ C := by
  induction is generalizing H C with
  | nil => rfl
  | cons i is ih =>
    change A ⊆ liftAlong (Frankl.raised H i) is (raiseRow H i C) ↔ _
    rw [ih (hH.raised i) (Finset.mem_image.mpr ⟨C, hC, rfl⟩), hH.subset_raiseRow_iff hC hA i]

theorem UpIn.raiseAlong {H : Family α} {j : α} (hH : UpIn H j) (is : List α) :
    UpIn (Frankl.raiseAlong H is) j := by
  induction is generalizing H with
  | nil => exact hH
  | cons i is ih => exact ih (hH.raised i)

theorem raiseAlong_processed_up (H : Family α) (is : List α) :
    ∀ j ∈ is, UpIn (raiseAlong H is) j := by
  induction is generalizing H with
  | nil => simp
  | cons i is ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (raised_upIn H j).raiseAlong is
    · exact ih (raised H i) j hj

theorem raiseAlong_on {H : Family α} {U : Finset α} (hH : ∀ C ∈ H, C ⊆ U)
    (is : List α) (his : ∀ i ∈ is, i ∈ U) : ∀ C ∈ raiseAlong H is, C ⊆ U := by
  induction is generalizing H with
  | nil => exact hH
  | cons i is ih =>
    apply ih
    · intro C hC
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      apply (raiseRow_subset_insert H i D).trans
      exact Finset.insert_subset (his i List.mem_cons_self) (hH D hD)
    · intro j hj
      exact his j (List.mem_cons_of_mem _ hj)

/-- A family upward closed in every ground-set coordinate is an upset on that ground set. -/
def UpwardOn (H : Family α) (U : Finset α) : Prop :=
  ∀ ⦃C⦄, C ∈ H → ∀ ⦃D⦄, C ⊆ D → D ⊆ U → D ∈ H

theorem upwardOn_of_upIn {H : Family α} {U : Finset α}
    (hH : ∀ i ∈ U, UpIn H i) : UpwardOn H U := by
  have fold : ∀ S : Finset α, S ⊆ U → ∀ C ∈ H, C ∪ S ∈ H := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      intro hSU C hC
      have hiU := hSU (Finset.mem_insert_self _ _)
      have hS : S ⊆ U := fun j hj => hSU (Finset.mem_insert_of_mem hj)
      have h := hH i hiU (ih hS C hC)
      simpa only [Finset.union_insert] using h
  intro C hC D hCD hDU
  have h := fold D hDU C hC
  simpa only [Finset.union_eq_right.mpr hCD] using h

/-- Complementing a finite upset gives a downset. -/
theorem UpwardOn.complementRows {H : Family α} {U : Finset α} (hH : UpwardOn H U)
    (hOn : ∀ C ∈ H, C ⊆ U) : DownwardClosed (Frankl.complementRows U H) := by
  intro B hB A hAB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
  have hAU : A ⊆ U := hAB.trans Finset.sdiff_subset
  have hCD : C ⊆ U \ A := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨hOn C hC hi, ?_⟩
    intro hiA
    exact (Finset.mem_sdiff.mp (hAB hiA)).2 hi
  have hD : U \ A ∈ H := hH hC hCD Finset.sdiff_subset
  exact Finset.mem_image.mpr ⟨U \ A, hD, Finset.sdiff_sdiff_eq_self hAU⟩

/-- The simultaneous raising map on the actual finite ground set. -/
def reimerMap (F : Family α) : Finset α → Finset α := liftAlong F (support F).toList

def reimerImage (F : Family α) : Family α := raiseAlong F (support F).toList

@[simp] theorem reimerImage_eq_image (F : Family α) : reimerImage F = F.image (reimerMap F) :=
  raiseAlong_image _ _

@[simp] theorem reimerImage_card (F : Family α) : (reimerImage F).card = F.card := raiseAlong_card _ _

theorem reimerMap_injOn (F : Family α) : Set.InjOn (reimerMap F) (F : Set (Finset α)) := liftAlong_injOn _ _

theorem reimerImage_on (F : Family α) : ∀ C ∈ reimerImage F, C ⊆ support F := by
  apply raiseAlong_on
  · intro C hC i hi
    exact mem_support.mpr ⟨C, hC, hi⟩
  · intro i hi
    exact Finset.mem_toList.mp hi

theorem reimerImage_upwardOn (F : Family α) : UpwardOn (reimerImage F) (support F) := by
  apply upwardOn_of_upIn
  intro i hi
  exact raiseAlong_processed_up F _ i (Finset.mem_toList.mpr hi)

theorem reimerMap_subset {F : Family α} {C : Finset α} (hC : C ∈ F) : C ⊆ reimerMap F C :=
  subset_liftAlong _ hC

theorem UnionClosed.subset_reimerMap_iff {F : Family α} (hF : UnionClosed F)
    {C A : Finset α} (hC : C ∈ F) (hA : A ∈ F) : A ⊆ reimerMap F C ↔ A ⊆ C :=
  UnionStable.subset_liftAlong_iff hF _ hC hA

def rowInterval (U C D : Finset α) : Family α := U.powerset.filter fun S => C ⊆ S ∧ S ⊆ D

/-- Reimer's intervals between each original row and its raised image are pairwise disjoint. -/
theorem UnionClosed.reimerIntervals_disjoint {F : Family α} (hF : UnionClosed F) :
    (F : Set (Finset α)).PairwiseDisjoint (fun C => rowInterval (support F) C (reimerMap F C)) := by
  intro C hC D hD hne
  apply Finset.disjoint_left.mpr
  intro S hSC hSD
  obtain ⟨_, hCS, hSfC⟩ := Finset.mem_filter.mp hSC
  obtain ⟨_, hDS, hSfD⟩ := Finset.mem_filter.mp hSD
  have hCD := (hF.subset_reimerMap_iff hD hC).mp (hCS.trans hSfD)
  have hDC := (hF.subset_reimerMap_iff hC hD).mp (hDS.trans hSfC)
  exact hne (Finset.Subset.antisymm hCD hDC)

end Frankl
