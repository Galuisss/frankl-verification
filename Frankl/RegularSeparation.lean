import Frankl.Family

/-! Identifying identical incidence columns preserves every row and frequency. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- The incidence column of an element, viewed as a subfamily. -/
def incidence (F : Family α) (i : α) : Family α := F.filter fun A => i ∈ A

/-- Replace each element by its incidence column. -/
def separateRow (F : Family α) (A : Finset α) : Finset (Family α) :=
  A.image (incidence F)

/-- Identify precisely the elements with identical incidence columns. -/
def separate (F : Family α) : Family (Family α) := F.image (separateRow F)

@[simp] theorem mem_incidence {F : Family α} {i : α} {A : Finset α} :
    A ∈ incidence F i ↔ A ∈ F ∧ i ∈ A := by simp [incidence]

theorem incidence_mem_separateRow {F : Family α} {A : Finset α} (hA : A ∈ F)
    (i : α) : incidence F i ∈ separateRow F A ↔ i ∈ A := by
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    have hc : A ∈ incidence F j := mem_incidence.mpr ⟨hA, hj⟩
    rw [hji] at hc
    exact (mem_incidence.mp hc).2
  · intro hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem separateRow_injOn (F : Family α) : Set.InjOn (separateRow F) (F : Set (Finset α)) := by
  intro A hA B hB h
  ext i
  rw [← incidence_mem_separateRow hA i, ← incidence_mem_separateRow hB i, h]

@[simp] theorem separate_card (F : Family α) : (separate F).card = F.card := by
  exact Finset.card_image_of_injOn (separateRow_injOn F)

@[simp] theorem separateRow_union (F : Family α) (A B : Finset α) :
    separateRow F (A ∪ B) = separateRow F A ∪ separateRow F B := by
  exact Finset.image_union _ _

theorem UnionClosed.separate {F : Family α} (hF : UnionClosed F) :
    UnionClosed (separate F) := by
  intro A hA B hB
  obtain ⟨A, hA', rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B, hB', rfl⟩ := Finset.mem_image.mp hB
  exact Finset.mem_image.mpr ⟨A ∪ B, hF hA' hB', separateRow_union F A B⟩

@[simp] theorem support_separate (F : Family α) :
    support (separate F) = (support F).image (incidence F) := by
  ext c
  constructor
  · intro hc
    obtain ⟨C, hC, hc⟩ := mem_support.mp hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨i, mem_support.mpr ⟨A, hA, hi⟩, rfl⟩
  · intro hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨A, hA, hi⟩ := mem_support.mp hi
    exact mem_support.mpr ⟨separateRow F A, Finset.mem_image.mpr ⟨A, hA, rfl⟩,
      Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

theorem HasNonempty.separate {F : Family α} (hF : HasNonempty F) :
    HasNonempty (separate F) := by
  rw [hasNonempty_iff, support_separate]
  exact (Finset.image_nonempty).mpr (hasNonempty_iff.mp hF)

theorem count_separate (F : Family α) (i : α) :
    count (separate F) (incidence F i) = count F i := by
  unfold count
  symm
  apply Finset.card_bij (fun A _ => separateRow F A)
  · intro A hA
    obtain ⟨hA, hi⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, hA, rfl⟩,
      (incidence_mem_separateRow hA i).mpr hi⟩
  · intro A hA B hB h
    exact separateRow_injOn F (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 h
  · intro C hC
    obtain ⟨hC, hi⟩ := Finset.mem_filter.mp hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, (incidence_mem_separateRow hA i).mp hi⟩, rfl⟩

@[simp] theorem frequency_separate (F : Family α) (i : α) :
    frequency (separate F) (incidence F i) = frequency F i := by
  simp [frequency, count_separate]

theorem separate_separating (F : Family α) : Separating (separate F) := by
  intro c hc d hd h
  rw [support_separate] at hc hd
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  ext A
  by_cases hA : A ∈ F
  · have hrow : separateRow F A ∈ separate F := Finset.mem_image.mpr ⟨A, hA, rfl⟩
    simpa only [mem_incidence, hA, true_and,
      incidence_mem_separateRow hA] using h (separateRow F A) hrow
  · simp [hA]

theorem Regular.separate {F : Family α} (hF : Regular F) : Regular (separate F) := by
  intro c hc d hd
  rw [support_separate] at hc hd
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  simpa only [count_separate] using hF hi hj

theorem HasFrequency.separate {F : Family α} {b : ℝ} (hF : HasFrequency F b) :
    HasFrequency (separate F) b := by
  intro c hc
  rw [support_separate] at hc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
  simpa only [frequency_separate] using hF i hi

@[simp] theorem maxCount_separate (F : Family α) : maxCount (separate F) = maxCount F := by
  unfold maxCount
  rw [support_separate, Finset.sup_image]
  congr 1
  funext i
  exact count_separate F i

@[simp] theorem maxFrequency_separate (F : Family α) :
    maxFrequency (separate F) = maxFrequency F := by
  simp [maxFrequency]

/-- Column identification produces a separating family with exactly the same row count,
common frequency, and union closure. -/
theorem exists_separating {F : Family α} {b : ℝ} (hu : UnionClosed F)
    (hn : HasNonempty F) (hb : HasFrequency F b) :
    ∃ G : Family (Family α), UnionClosed G ∧ HasNonempty G ∧ Separating G ∧
      HasFrequency G b ∧ G.card = F.card :=
  ⟨separate F, hu.separate, hn.separate, separate_separating F, hb.separate, separate_card F⟩

end Frankl
