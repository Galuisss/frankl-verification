import Frankl.RegularBlocks
import Frankl.RegularPatternLift

/-! Exact regularization with a quantitative bound on the number of added rows. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Exact incidence correction after duplicating columns into 2h²-bit blocks. -/
theorem exists_exact_regularization {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (a h : ℕ) (ha : ∀ i ∈ support F, a ≤ count F i)
    (hh : 2 ≤ h) (hpow : F.card ≤ 2 ^ (h - 1)) :
    ∃ G : Family (α × PatternGround (ZMod h)), ∃ M : ℕ,
      UnionClosed G ∧ HasNonempty G ∧ Regular G ∧
      G.card = F.card + M ∧ M ≤ 2 * h ^ 2 * ∑ i ∈ support F, (count F i - a) ∧
      (∀ p ∈ support G, count G p = a + M) := by
  classical
  haveI : NeZero h := ⟨by omega⟩
  let β := PatternGround (ZMod h)
  let B : Finset β := Finset.univ
  have hB : B.Nonempty := Finset.univ_nonempty
  have hblock : B.card = 2 * h ^ 2 := by
    simp only [B, β, Finset.card_univ, PatternGround, Fintype.card_prod, Fintype.card_bool, ZMod.card]
    ring
  have hbigger : h < B.card := by rw [hblock]; nlinarith
  have hex : ∀ i : α, ∃ K : Family β, IntersectionClosed K ∧ ∅ ∈ K ∧
      (∀ p, count K p = count F i - a) ∧
      K.card ≤ 1 + 2 * h ^ 2 * (count F i - a) ∧ (∀ S ∈ K, S.card ≤ h) := by
    intro i
    have hi : count F i - a ≤ 2 ^ (h - 1) :=
      (Nat.sub_le _ _).trans ((count_le_card F i).trans hpow)
    exact exists_missing_patterns h (count F i - a) hh hi
  choose K hkint hkempty hkcount hkcard hksmall using hex
  let D := duplicate F B
  let H := localizedPatterns (support F) K
  let U := support F ×ˢ B
  have hD : UnionClosed D := hu.duplicate B
  have hnD : HasNonempty D := by
    rw [hasNonempty_iff, support_duplicate]
    exact Finset.nonempty_product.mpr ⟨hasNonempty_iff.mp hn, hB⟩
  have hU : U ∈ D := by
    simpa only [D, support_duplicate] using hD.support_mem hnD.nonempty
  have hDU : ∀ A ∈ D, A ⊆ U := by
    intro A hA p hp
    have h := mem_support.mpr ⟨A, hA, hp⟩
    simpa only [D, support_duplicate] using h
  have hKB : ∀ i ∈ support F, ∀ S ∈ K i, S ⊆ B := by
    intro i hi S hS
    exact Finset.subset_univ _
  have hH : ∀ S ∈ H, S ⊆ U := support_localizedPatterns_subset hKB
  have hint : IntersectionClosed H := localizedPatterns_intersectionClosed (fun i _ => hkint i)
  have hempty : ∅ ∈ H := localizedPatterns_empty_mem _ _
  have hcompat : ∀ A ∈ D, ∀ S ∈ H, Disjoint A S ∨ S ⊆ A :=
    duplicate_localized_compatible F B K hKB
  have hproper : ∀ i ∈ support F, ∀ S ∈ K i, S ⊂ B := by
    intro i hi S hS
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hKB i hi S hS, ?_⟩
    intro heq
    have hsmall := hksmall i S hS
    rw [heq] at hsmall
    omega
  have hnew : ∀ S ∈ H, S ≠ ∅ → U \ S ∉ D := localized_complement_new hproper
  have hdegrees : ∀ p ∈ U, count D p = a + count H p := by
    rintro ⟨i, b⟩ hp
    obtain ⟨hi, hb⟩ := Finset.mem_product.mp hp
    rw [count_duplicate F hb, count_localizedPatterns hi, hkcount]
    exact (Nat.add_sub_of_le (ha i hi)).symm
  let G := corrected D H U
  let M := H.card - 1
  have hcardH : 1 ≤ H.card := Finset.card_pos.mpr ⟨∅, hempty⟩
  have hcard : G.card = F.card + M := by
    have hc := corrected_card hH hU hempty hnew
    rw [duplicate_card F hB] at hc
    change (corrected D H U).card = F.card + (H.card - 1)
    omega
  have hM : M ≤ 2 * h ^ 2 * ∑ i ∈ support F, (count F i - a) := by
    have hc := localizedPatterns_card_le (support F) K (fun i _ => hkempty i)
    have hs : ∑ i ∈ support F, ((K i).card - 1) ≤
        2 * h ^ 2 * ∑ i ∈ support F, (count F i - a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hh := hkcard i
      omega
    change H.card - 1 ≤ _
    change H.card ≤ _ at hc
    omega
  have hUG : support G = U := by
    ext p
    constructor
    · intro hp
      obtain ⟨A, hA, hp⟩ := mem_support.mp hp
      rcases Finset.mem_union.mp hA with hA | hA
      · exact hDU A hA hp
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
        exact (Finset.mem_sdiff.mp hp).1
    · intro hp
      exact mem_support.mpr ⟨U, Finset.mem_union_left _ hU, hp⟩
  refine ⟨G, M, hD.corrected hU hDU hint hcompat, ?_,
    corrected_regular hDU hH hU hempty hnew hdegrees, hcard, hM, ?_⟩
  · rw [hasNonempty_iff, hUG]
    exact Finset.nonempty_product.mpr ⟨hasNonempty_iff.mp hn, hB⟩
  · intro p hp
    rw [hUG] at hp
    have hc := corrected_count_add hH hU hempty hnew hp
    rw [hdegrees p hp] at hc
    change count (corrected D H U) p = a + (H.card - 1)
    omega

end Frankl
