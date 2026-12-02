import Frankl.RegularConstructions
import Frankl.RegularCorrection

/-! Translation-invariant downsets supply almost any desired common missing degree. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α] [Fintype α] [AddGroup α]

/-- A family closed under taking subsets. -/
def DownwardClosed (H : Family α) : Prop := ∀ ⦃S⦄, S ∈ H → ∀ ⦃T⦄, T ⊆ S → T ∈ H

/-- Translate a finite set in a finite group. -/
def translate (t : α) (S : Finset α) : Finset α := S.image (t + ·)

@[simp] theorem translate_zero (S : Finset α) : translate 0 S = S := by simp [translate]

@[simp] theorem translate_translate (t u : α) (S : Finset α) :
    translate t (translate u S) = translate (t + u) S := by
  simp only [translate, Finset.image_image, Function.comp_def, add_assoc]

@[simp] theorem translate_card (t : α) (S : Finset α) : (translate t S).card = S.card := by
  exact Finset.card_image_of_injective S (add_right_injective t)

/-- Invariance under every translation of the ground set. -/
def ShiftInvariant (H : Family α) : Prop := ∀ t S, S ∈ H → translate t S ∈ H

/-- The empty pattern and all singleton patterns. -/
def singletonPatterns : Family α := Finset.univ.filter fun S => S.card ≤ 1

omit [DecidableEq α] [AddGroup α] in
@[simp] theorem mem_singletonPatterns {S : Finset α} :
    S ∈ (singletonPatterns : Family α) ↔ S.card ≤ 1 := by simp [singletonPatterns]

theorem singletonPatterns_downward : DownwardClosed (singletonPatterns : Family α) := by
  intro S hS T hT
  exact mem_singletonPatterns.mpr ((Finset.card_le_card hT).trans (mem_singletonPatterns.mp hS))

theorem singletonPatterns_shift : ShiftInvariant (singletonPatterns : Family α) := by
  intro t S hS
  simpa only [mem_singletonPatterns, translate_card] using hS

@[simp] theorem count_singletonPatterns (i : α) : count (singletonPatterns : Family α) i = 1 := by
  have heq : (singletonPatterns : Family α).filter (fun S => i ∈ S) = {{i}} := by
    ext S
    simp only [Finset.mem_filter, mem_singletonPatterns, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hi⟩
      ext j
      constructor
      · intro hj
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hc j hj i hi)
      · intro hj
        simpa only [Finset.mem_singleton.mp hj] using hi
    · rintro rfl
      simp
  unfold count
  rw [heq, Finset.card_singleton]

theorem ShiftInvariant.mapFamily_eq {H : Family α} (hH : ShiftInvariant H) (t : α) :
    mapFamily (t + ·) H = H := by
  ext S
  constructor
  · intro hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact hH t T hT
  · intro hS
    exact Finset.mem_image.mpr ⟨translate (-t) S, hH (-t) S hS, by
      change translate t (translate (-t) S) = S
      simp⟩

/-- A transitive symmetry forces all incidence counts to agree. -/
theorem ShiftInvariant.count_eq {H : Family α} (hH : ShiftInvariant H) (i j : α) :
    count H i = count H j := by
  have h := count_mapFamily (add_right_injective (i - j)) H j
  rw [hH.mapFamily_eq] at h
  simpa only [sub_add_cancel] using h

theorem DownwardClosed.intersectionClosed {H : Family α} (hH : DownwardClosed H) :
    IntersectionClosed H := by
  intro S hS T hT
  exact hH hS Finset.inter_subset_left

/-- All translations of one pattern. -/
def translationOrbit (S : Finset α) : Family α := Finset.univ.image fun t => translate t S

theorem translationOrbit_card_le (S : Finset α) :
    (translationOrbit S).card ≤ Fintype.card α := by
  exact (Finset.card_image_le).trans_eq (Finset.card_univ)

theorem mem_translationOrbit_self (S : Finset α) : S ∈ translationOrbit S := by
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, translate_zero S⟩

theorem translationOrbit_shift (S : Finset α) : ShiftInvariant (translationOrbit S) := by
  intro t T hT
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hT
  exact Finset.mem_image.mpr ⟨t + u, Finset.mem_univ _, (translate_translate t u S).symm⟩

/-- A finite maximality argument chooses a common degree within one orbit-size of any
    prescribed target. This replaces explicit enumeration of cyclic subset orbits. -/
theorem exists_approximate_missing_degree (r : ℕ) (hr : 1 ≤ r)
    (hcap : r ≤ count (Finset.univ : Family α) 0) :
    ∃ H : Family α, DownwardClosed H ∧ ShiftInvariant H ∧ singletonPatterns ⊆ H ∧
      count H 0 ≤ r ∧ r < count H 0 + Fintype.card α := by
  classical
  let candidates : Finset (Family α) := Finset.univ.filter fun H =>
    DownwardClosed H ∧ ShiftInvariant H ∧ singletonPatterns ⊆ H ∧ count H 0 ≤ r
  have hbase : (singletonPatterns : Family α) ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, singletonPatterns_downward,
      singletonPatterns_shift, fun _ h => h, by simpa only [count_singletonPatterns] using hr⟩
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_, hbase⟩
  obtain ⟨hd, hs, hbaseH, hdegree⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H, hd, hs, hbaseH, hdegree, ?_⟩
  by_contra hgap
  have hgap : count H 0 + Fintype.card α ≤ r := Nat.le_of_not_gt hgap
  have hnotfull : H ≠ Finset.univ := by
    intro heq
    rw [heq] at hgap
    have hn : 0 < Fintype.card α := Fintype.card_pos
    omega
  let missing : Finset (Finset α) := Finset.univ \ H
  have hmissing : missing.Nonempty := by
    by_contra hm
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hm
    have hfull : (Finset.univ : Family α) ⊆ H := Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact hnotfull (Finset.eq_univ_of_forall fun S => hfull (Finset.mem_univ S))
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image missing Finset.card hmissing
  have hSn : S ∉ H := (Finset.mem_sdiff.mp hS).2
  have hsmall : ∀ T : Finset α, T.card < S.card → T ∈ H := by
    intro T hT
    by_contra hTn
    have hTm : T ∈ missing := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hTn⟩
    have h := hmin T hTm
    omega
  let H' := H ∪ translationOrbit S
  have hd' : DownwardClosed H' := by
    intro T hT W hW
    rcases Finset.mem_union.mp hT with hT | hT
    · exact Finset.mem_union_left _ (hd hT hW)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hT
      by_cases heq : W = translate t S
      · exact Finset.mem_union_right _ (heq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      · have hc : W.card < S.card := by
          have hss : W ⊂ translate t S := Finset.ssubset_iff_subset_ne.mpr ⟨hW, heq⟩
          simpa only [translate_card] using Finset.card_lt_card hss
        exact Finset.mem_union_left _ (hsmall W hc)
  have hs' : ShiftInvariant H' := by
    intro t T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · exact Finset.mem_union_left _ (hs t T hT)
    · exact Finset.mem_union_right _ (translationOrbit_shift S t T hT)
  have hbase' : singletonPatterns ⊆ H' := fun T hT => Finset.mem_union_left _ (hbaseH hT)
  have hdegree' : count H' 0 ≤ r := by
    have hcount := count_union_add_count_inter H (translationOrbit S) 0
    have horbit := (count_le_card (translationOrbit S) 0).trans (translationOrbit_card_le S)
    change count (H ∪ translationOrbit S) 0 ≤ r
    omega
  have hcand' : H' ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd', hs', hbase', hdegree'⟩
  have hle := hmax H' hcand'
  have hss : H ⊂ H' := by
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
      fun heq => hSn (heq ▸ Finset.mem_union_right _ (mem_translationOrbit_self S))⟩
  have hlt := Finset.card_lt_card hss
  omega

end Frankl
