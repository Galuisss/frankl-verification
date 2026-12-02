import Frankl.RegularConstructions
import Frankl.RegularCorrection

/-! Duplicate each old column into a block and localize missing patterns to blocks. -/

noncomputable section

namespace Frankl

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Replace each element by all bits in a fixed nonempty block. -/
def duplicateRow (B : Finset β) (A : Finset α) : Finset (α × β) := A ×ˢ B

def duplicate (F : Family α) (B : Finset β) : Family (α × β) := F.image (duplicateRow B)

theorem duplicateRow_injective {B : Finset β} (hB : B.Nonempty) :
    Function.Injective (duplicateRow B : Finset α → Finset (α × β)) := by
  intro A C h
  obtain ⟨b, hb⟩ := hB
  ext i
  have hi := Finset.ext_iff.mp h (i, b)
  simpa only [duplicateRow, Finset.mem_product, hb, and_true] using hi

@[simp] theorem duplicate_card (F : Family α) {B : Finset β} (hB : B.Nonempty) :
    (duplicate F B).card = F.card :=
  Finset.card_image_of_injective _ (duplicateRow_injective hB)

@[simp] theorem count_duplicate (F : Family α) {B : Finset β} {b : β} (hb : b ∈ B) (i : α) :
    count (duplicate F B) (i, b) = count F i := by
  unfold count duplicate
  rw [Finset.filter_image]
  simp only [duplicateRow, Finset.mem_product, hb, and_true]
  exact Finset.card_image_of_injective _ (duplicateRow_injective ⟨b, hb⟩)

theorem UnionClosed.duplicate {F : Family α} (hF : UnionClosed F) (B : Finset β) :
    UnionClosed (Frankl.duplicate F B) := by
  intro A hA C hC
  obtain ⟨A, hA', rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨C, hC', rfl⟩ := Finset.mem_image.mp hC
  have heq : duplicateRow B (A ∪ C) = duplicateRow B A ∪ duplicateRow B C := by
    ext p
    simp only [duplicateRow, Finset.mem_product, Finset.mem_union]
    tauto
  exact Finset.mem_image.mpr ⟨A ∪ C, hF hA' hC', heq⟩

@[simp] theorem support_duplicate (F : Family α) (B : Finset β) :
    support (duplicate F B) = support F ×ˢ B := by
  ext p
  constructor
  · intro hp
    obtain ⟨A, hA, hp⟩ := mem_support.mp hp
    obtain ⟨A, hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hi, hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨mem_support.mpr ⟨A, hA', hi⟩, hb⟩
  · intro hp
    obtain ⟨hi, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨A, hA, hi⟩ := mem_support.mp hi
    exact mem_support.mpr ⟨duplicateRow B A, Finset.mem_image.mpr ⟨A, hA, rfl⟩,
      Finset.mem_product.mpr ⟨hi, hb⟩⟩

/-- Put the patterns K i into column i, sharing their empty pattern. -/
def localizedPatterns (S : Finset α) (K : α → Family β) : Family (α × β) :=
  insert ∅ (S.biUnion fun i => mapFamily (fun b => (i, b)) (K i))

@[simp] theorem mem_localizedPatterns {S : Finset α} {K : α → Family β} {W : Finset (α × β)} :
    W ∈ localizedPatterns S K ↔ W = ∅ ∨
      ∃ i ∈ S, ∃ T ∈ K i, T.image (fun b => (i, b)) = W := by
  simp [localizedPatterns, mapFamily]

@[simp] theorem localizedPatterns_empty_mem (S : Finset α) (K : α → Family β) :
    ∅ ∈ localizedPatterns S K := Finset.mem_insert_self _ _

theorem count_localizedPatterns {S : Finset α} {K : α → Family β} {i : α} (hi : i ∈ S) (b : β) :
    count (localizedPatterns S K) (i, b) = count (K i) b := by
  unfold count
  symm
  apply Finset.card_bij (fun T _ => T.image (fun b => (i, b)))
  · intro T hT
    obtain ⟨hT, hb⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨mem_localizedPatterns.mpr (Or.inr ⟨i, hi, T, hT, rfl⟩),
      Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  · intro T hT U hU h
    exact Finset.image_injective (fun x y h => congrArg Prod.snd h) h
  · intro W hW
    obtain ⟨hW, hp⟩ := Finset.mem_filter.mp hW
    rcases mem_localizedPatterns.mp hW with rfl | hW
    · exact False.elim (Finset.notMem_empty _ hp)
    · obtain ⟨j, hj, T, hT, rfl⟩ := hW
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hp
      have hji : j = i := congrArg Prod.fst heq
      have hcb : c = b := congrArg Prod.snd heq
      subst j
      subst c
      exact ⟨T, Finset.mem_filter.mpr ⟨hT, hc⟩, rfl⟩

theorem support_localizedPatterns_subset {S : Finset α} {K : α → Family β} {B : Finset β}
    (hK : ∀ i ∈ S, ∀ T ∈ K i, T ⊆ B) :
    ∀ W ∈ localizedPatterns S K, W ⊆ S ×ˢ B := by
  intro W hW
  rcases mem_localizedPatterns.mp hW with rfl | hW
  · exact Finset.empty_subset _
  · obtain ⟨i, hi, T, hT, rfl⟩ := hW
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hi, hK i hi T hT hb⟩

theorem localizedPatterns_intersectionClosed {S : Finset α} {K : α → Family β}
    (hK : ∀ i ∈ S, IntersectionClosed (K i)) : IntersectionClosed (localizedPatterns S K) := by
  intro W hW V hV
  rcases mem_localizedPatterns.mp hW with rfl | hW
  · simpa using localizedPatterns_empty_mem S K
  rcases mem_localizedPatterns.mp hV with rfl | hV
  · simpa using localizedPatterns_empty_mem S K
  obtain ⟨i, hi, T, hT, rfl⟩ := hW
  obtain ⟨j, hj, U, hU, rfl⟩ := hV
  by_cases hij : i = j
  · subst j
    have heq : T.image (fun b => (i, b)) ∩ U.image (fun b => (i, b)) =
        (T ∩ U).image (fun b => (i, b)) := by
      exact (Finset.image_inter T U (fun x y h => congrArg Prod.snd h)).symm
    rw [heq]
    exact mem_localizedPatterns.mpr (Or.inr ⟨i, hi, T ∩ U, hK i hi hT hU, rfl⟩)
  · have heq : T.image (fun b => (i, b)) ∩ U.image (fun b => (j, b)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hpT, hpU⟩ := Finset.mem_inter.mp hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpT
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hpU
      exact hij (congrArg Prod.fst heq).symm
    rw [heq]
    exact localizedPatterns_empty_mem S K

theorem duplicate_localized_compatible (F : Family α) (B : Finset β) (K : α → Family β)
    (hK : ∀ i ∈ support F, ∀ T ∈ K i, T ⊆ B) :
    ∀ A ∈ duplicate F B, ∀ W ∈ localizedPatterns (support F) K, Disjoint A W ∨ W ⊆ A := by
  intro A hA W hW
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA
  rcases mem_localizedPatterns.mp hW with rfl | hW
  · exact Or.inr (Finset.empty_subset _)
  · obtain ⟨i, hi, T, hT, rfl⟩ := hW
    by_cases hiA : i ∈ A
    · right
      intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hiA, hK i hi T hT hb⟩
    · left
      apply Finset.disjoint_left.mpr
      intro p hpA hpT
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpT
      exact hiA (Finset.mem_product.mp hpA).1

/-- A missing pattern occupying a proper nonempty part of one block gives a new row. -/
theorem localized_complement_new {F : Family α} {B : Finset β} {K : α → Family β}
    (hK : ∀ i ∈ support F, ∀ T ∈ K i, T ⊂ B) :
    ∀ W ∈ localizedPatterns (support F) K, W ≠ ∅ →
      (support F ×ˢ B) \ W ∉ duplicate F B := by
  intro W hW hne hrow
  rcases mem_localizedPatterns.mp hW with he | hW
  · exact hne he
  obtain ⟨i, hi, T, hT, rfl⟩ := hW
  obtain ⟨A, hA, heq⟩ := Finset.mem_image.mp hrow
  have hTne : T.Nonempty := by
    by_contra h
    have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact hne (by simp [he])
  obtain ⟨b, hb⟩ := hTne
  have hBT := hK i hi T hT
  obtain ⟨c, hcB, hcT⟩ := Finset.exists_of_ssubset hBT
  have hbB := (Finset.ssubset_iff_subset_ne.mp hBT).1 hb
  have hiA : i ∉ A := by
    intro hiA
    have hp : (i, b) ∈ duplicateRow B A := Finset.mem_product.mpr ⟨hiA, hbB⟩
    rw [heq] at hp
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  have hp : (i, c) ∈ (support F ×ˢ B) \ T.image (fun b => (i, b)) := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_product.mpr ⟨hi, hcB⟩, ?_⟩
    intro h
    obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp h
    have hdc' : d = c := congrArg Prod.snd hdc
    exact hcT (hdc' ▸ hd)
  rw [← heq] at hp
  exact hiA (Finset.mem_product.mp hp).1

/-- Localizing patterns shares their empty member instead of repeating it once per block. -/
theorem localizedPatterns_card_le (S : Finset α) (K : α → Family β)
    (hempty : ∀ i ∈ S, ∅ ∈ K i) :
    (localizedPatterns S K).card ≤ 1 + ∑ i ∈ S, ((K i).card - 1) := by
  have heq : (localizedPatterns S K).erase ∅ =
      S.biUnion (fun i => (mapFamily (fun b => (i, b)) (K i)).erase ∅) := by
    ext W
    simp only [Finset.mem_erase, mem_localizedPatterns, Finset.mem_biUnion, mapFamily, Finset.mem_image]
    tauto
  have hcard : (localizedPatterns S K).card = 1 + ((localizedPatterns S K).erase ∅).card := by
    have h := Finset.card_erase_add_one (localizedPatterns_empty_mem S K)
    omega
  rw [hcard, heq]
  apply Nat.add_le_add_left
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro i hi
  have he : (∅ : Finset (α × β)) ∈ mapFamily (fun b => (i, b)) (K i) :=
    Finset.mem_image.mpr ⟨∅, hempty i hi, by simp⟩
  rw [Finset.card_erase_of_mem he, mapFamily_card (fun x y h => congrArg Prod.snd h)]

end Frankl
