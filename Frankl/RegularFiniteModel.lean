import Frankl.RegularConstructions

/-! Every finite family has a finite-ordinal representation, even on an infinite ambient type. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- A row restricted to the finite subtype of elements actually occurring in the family. -/
def restrictRow (F : Family α) (A : Finset α) : Finset (support F) :=
  (support F).attach.filter fun i => i.1 ∈ A

def restrictFamily (F : Family α) : Family (support F) := F.image (restrictRow F)

theorem restrictRow_image {F : Family α} {A : Finset α} (hA : A ∈ F) :
    (restrictRow F A).image Subtype.val = A := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    let j : support F := ⟨i, mem_support.mpr ⟨A, hA, hi⟩⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩, rfl⟩

@[simp] theorem mapFamily_restrictFamily (F : Family α) :
    mapFamily Subtype.val (restrictFamily F) = F := by
  unfold mapFamily restrictFamily
  rw [Finset.image_image]
  calc
    _ = F.image id := by
      apply Finset.image_congr
      intro A hA
      exact restrictRow_image hA
    _ = F := Finset.image_id

theorem UnionClosed.restrictFamily {F : Family α} (hF : UnionClosed F) :
    UnionClosed (Frankl.restrictFamily F) := by
  apply UnionClosed.of_mapFamily Subtype.val_injective
  simpa only [mapFamily_restrictFamily] using hF

theorem HasNonempty.restrictFamily {F : Family α} (hF : HasNonempty F) :
    HasNonempty (Frankl.restrictFamily F) := by
  apply HasNonempty.of_mapFamily (f := Subtype.val)
  simpa only [mapFamily_restrictFamily] using hF

theorem Regular.restrictFamily {F : Family α} (hF : Regular F) :
    Regular (Frankl.restrictFamily F) := by
  apply Regular.of_mapFamily Subtype.val_injective
  simpa only [mapFamily_restrictFamily] using hF

theorem Separating.restrictFamily {F : Family α} (hF : Separating F) :
    Separating (Frankl.restrictFamily F) := by
  apply Separating.of_mapFamily Subtype.val_injective
  simpa only [mapFamily_restrictFamily] using hF

theorem HasFrequency.restrictFamily {F : Family α} {b : ℝ} (hF : HasFrequency F b) :
    HasFrequency (Frankl.restrictFamily F) b := by
  apply HasFrequency.of_mapFamily Subtype.val_injective
  simpa only [mapFamily_restrictFamily] using hF

@[simp] theorem maxFrequency_restrictFamily (F : Family α) :
    maxFrequency (restrictFamily F) = maxFrequency F := by
  have h := maxFrequency_mapFamily (f := Subtype.val) Subtype.val_injective (restrictFamily F)
  rw [mapFamily_restrictFamily] at h
  exact h.symm

@[simp] theorem restrictFamily_card (F : Family α) : (restrictFamily F).card = F.card := by
  have h := mapFamily_card (f := Subtype.val) Subtype.val_injective (restrictFamily F)
  rw [mapFamily_restrictFamily] at h
  exact h.symm

/-- Canonical finite-ordinal model of an arbitrary finite family. -/
def finiteModel (F : Family α) : Family (Fin (Fintype.card (support F))) :=
  mapFamily (Fintype.equivFin (support F)) (restrictFamily F)

@[simp] theorem finiteModel_card (F : Family α) : (finiteModel F).card = F.card := by
  simp [finiteModel, mapFamily_card (Fintype.equivFin (support F)).injective]

@[simp] theorem maxFrequency_finiteModel (F : Family α) : maxFrequency (finiteModel F) = maxFrequency F := by
  simp [finiteModel, maxFrequency_mapFamily (Fintype.equivFin (support F)).injective]

theorem UnionClosed.finiteModel {F : Family α} (hF : UnionClosed F) :
    UnionClosed (Frankl.finiteModel F) := hF.restrictFamily.mapFamily _

theorem HasNonempty.finiteModel {F : Family α} (hF : HasNonempty F) :
    HasNonempty (Frankl.finiteModel F) := hF.restrictFamily.mapFamily _

theorem Regular.finiteModel {F : Family α} (hF : Regular F) :
    Regular (Frankl.finiteModel F) :=
  hF.restrictFamily.mapFamily (Fintype.equivFin (support F)).injective

theorem Separating.finiteModel {F : Family α} (hF : Separating F) :
    Separating (Frankl.finiteModel F) :=
  hF.restrictFamily.mapFamily (Fintype.equivFin (support F)).injective

theorem HasFrequency.finiteModel {F : Family α} {b : ℝ} (hF : HasFrequency F b) :
    HasFrequency (Frankl.finiteModel F) b :=
  hF.restrictFamily.mapFamily (Fintype.equivFin (support F)).injective

end Frankl
