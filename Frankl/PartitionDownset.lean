import Frankl.PartitionScalar
import Frankl.RegularPatterns

/-! The generating-function bound for a finite downset. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

def generatingSum (F : Family α) (u : ℝ) : ℝ := ∑ C ∈ F, u ^ C.card

def lowerSlice (F : Family α) (i : α) : Family α := F.filter fun C => i ∉ C

def upperSlice (F : Family α) (i : α) : Family α := (F.filter fun C => i ∈ C).image (fun C => C.erase i)

theorem erase_injOn_present (F : Family α) (i : α) :
    Set.InjOn (fun C : Finset α => C.erase i) ((F.filter fun C => i ∈ C) : Set (Finset α)) := by
  intro C hC D hD h
  have hiC := (Finset.mem_filter.mp hC).2
  have hiD := (Finset.mem_filter.mp hD).2
  have h' := congrArg (insert i) h
  simpa only [Finset.insert_erase hiC, Finset.insert_erase hiD] using h'

theorem lowerSlice_downward {D : Family α} (hD : DownwardClosed D) (i : α) :
    DownwardClosed (lowerSlice D i) := by
  intro C hC T hTC
  obtain ⟨hC, hiC⟩ := Finset.mem_filter.mp hC
  exact Finset.mem_filter.mpr ⟨hD hC hTC, fun hiT => hiC (hTC hiT)⟩

theorem upperSlice_downward {D : Family α} (hD : DownwardClosed D) (i : α) :
    DownwardClosed (upperSlice D i) := by
  intro C hC T hTC
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨hB, hiB⟩ := Finset.mem_filter.mp hB
  have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTC h)).1 rfl
  have hIns : insert i T ⊆ B := Finset.insert_subset hiB (hTC.trans (Finset.erase_subset _ _))
  exact Finset.mem_image.mpr ⟨insert i T, Finset.mem_filter.mpr ⟨hD hB hIns,
    Finset.mem_insert_self _ _⟩, Finset.erase_insert hiT⟩

theorem upperSlice_subset_lowerSlice {D : Family α} (hD : DownwardClosed D) (i : α) :
    upperSlice D i ⊆ lowerSlice D i := by
  intro C hC
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  exact Finset.mem_filter.mpr ⟨hD (Finset.mem_filter.mp hB).1 (Finset.erase_subset _ _),
    Finset.notMem_erase _ _⟩

theorem lowerSlice_on {D : Family α} {U : Finset α} {i : α}
    (hOn : ∀ C ∈ D, C ⊆ insert i U) : ∀ C ∈ lowerSlice D i, C ⊆ U := by
  intro C hC j hj
  obtain ⟨hC, hiC⟩ := Finset.mem_filter.mp hC
  rcases Finset.mem_insert.mp (hOn C hC hj) with hji | hjU
  · exact False.elim (hiC (hji ▸ hj))
  · exact hjU

theorem upperSlice_on {D : Family α} {U : Finset α} {i : α}
    (hOn : ∀ C ∈ D, C ⊆ insert i U) : ∀ C ∈ upperSlice D i, C ⊆ U := by
  intro C hC j hj
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨hB, hiB⟩ := Finset.mem_filter.mp hB
  obtain ⟨hji, hjB⟩ := Finset.mem_erase.mp hj
  exact (Finset.mem_insert.mp (hOn B hB hjB)).resolve_left hji

theorem slice_cards (D : Family α) (i : α) : (lowerSlice D i).card + (upperSlice D i).card = D.card := by
  have hcard : (upperSlice D i).card = (D.filter fun C => i ∈ C).card :=
    Finset.card_image_of_injOn (erase_injOn_present D i)
  have h := Finset.card_filter_add_card_filter_not (s := D) (fun C => i ∈ C)
  change (D.filter fun C => i ∉ C).card + (upperSlice D i).card = _
  omega

theorem generatingSum_slices (D : Family α) (i : α) (u : ℝ) :
    generatingSum D u = generatingSum (lowerSlice D i) u + u * generatingSum (upperSlice D i) u := by
  have hupper : u * generatingSum (upperSlice D i) u =
      ∑ C ∈ D.filter (fun C => i ∈ C), u ^ C.card := by
    unfold generatingSum upperSlice
    rw [Finset.sum_image (erase_injOn_present D i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C hC
    have hiC := (Finset.mem_filter.mp hC).2
    rw [← Finset.card_erase_add_one hiC, pow_succ]
    ring
  rw [hupper]
  exact (Finset.sum_filter_add_sum_filter_not (s := D) (p := fun C => i ∈ C)
    (f := fun C => u ^ C.card)).symm.trans (by unfold generatingSum lowerSlice; ring)

/-- A downset has at most N^{log₂(1+u)} as its u-generating sum for u≥1. -/
theorem downset_generating_bound (U : Finset α) {D : Family α}
    (hOn : ∀ C ∈ D, C ⊆ U) (hD : DownwardClosed D) (u : ℝ) (hu : 1 ≤ u) :
    generatingSum D u ≤ (D.card : ℝ) ^ downsetExponent u := by
  have hd : 1 ≤ downsetExponent u := downsetExponent_ge_one hu
  have hd0 : downsetExponent u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hd)
  induction U using Finset.induction_on generalizing D with
  | empty =>
    by_cases he : D = ∅
    · simp [he, generatingSum, Real.zero_rpow hd0]
    · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hCe : C = ∅ := Finset.subset_empty.mp (hOn C hC)
      have hDe : D = {∅} := by
        apply Finset.Subset.antisymm
        · intro A hA
          exact Finset.mem_singleton.mpr (Finset.subset_empty.mp (hOn A hA))
        · exact Finset.singleton_subset_iff.mpr (hCe ▸ hC)
      simp [hDe, generatingSum]
  | @insert i U hi ih =>
    have h0 := ih (lowerSlice_on hOn) (lowerSlice_downward hD i)
    have h1 := ih (upperSlice_on hOn) (upperSlice_downward hD i)
    have hcards := slice_cards D i
    have hba : ((upperSlice D i).card : ℝ) ≤ (lowerSlice D i).card := by
      exact_mod_cast Finset.card_le_card (upperSlice_subset_lowerSlice hD i)
    have hscalar := downset_slice_inequality (Nat.cast_nonneg (upperSlice D i).card) hba
      (by linarith : 0 ≤ u) hd (two_rpow_downsetExponent hu)
    rw [generatingSum_slices D i u]
    calc
      _ ≤ ((lowerSlice D i).card : ℝ) ^ downsetExponent u +
          u * ((upperSlice D i).card : ℝ) ^ downsetExponent u :=
        add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by linarith))
      _ ≤ _ := hscalar
      _ = _ := by rw [← Nat.cast_add, hcards]

end Frankl
