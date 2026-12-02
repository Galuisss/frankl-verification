import Frankl.RegularPatterns

/-! Lift an almost-correct regular downset and correct its degree by bipartite edges. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α] [Fintype α] [AddGroup α]

abbrev PatternGround (α : Type*) := α × (Bool × α)

def horizontalPatterns (H : Family α) : Family (PatternGround α) :=
  Finset.univ.biUnion fun l => mapFamily (fun a => (a, l)) H

@[simp] theorem mem_horizontalPatterns {H : Family α} {W : Finset (PatternGround α)} :
    W ∈ horizontalPatterns H ↔ ∃ l, ∃ S ∈ H, S.image (fun a => (a, l)) = W := by
  simp [horizontalPatterns, mapFamily]

theorem horizontalPatterns_count (H : Family α) (a : α) (l : Bool × α) :
    count (horizontalPatterns H) (a, l) = count H a := by
  unfold count
  symm
  apply Finset.card_bij (fun S _ => S.image (fun a => (a, l)))
  · intro S hS
    obtain ⟨hS, ha⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨mem_horizontalPatterns.mpr ⟨l, S, hS, rfl⟩,
      Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  · intro S hS T hT h
    exact Finset.image_injective (fun x y hxy => congrArg Prod.fst hxy) h
  · intro W hW
    obtain ⟨hW, haw⟩ := Finset.mem_filter.mp hW
    obtain ⟨l', S, hS, rfl⟩ := mem_horizontalPatterns.mp hW
    obtain ⟨b, hb, hbl⟩ := Finset.mem_image.mp haw
    have heq : l' = l := congrArg Prod.snd hbl
    have hba : b = a := congrArg Prod.fst hbl
    subst l'
    subst b
    exact ⟨S, Finset.mem_filter.mpr ⟨hS, hb⟩, rfl⟩

theorem horizontalPatterns_downward {H : Family α} (hH : DownwardClosed H) :
    DownwardClosed (horizontalPatterns H) := by
  intro W hW V hV
  obtain ⟨l, S, hS, rfl⟩ := mem_horizontalPatterns.mp hW
  let T := S.filter fun a => (a, l) ∈ V
  have hT : T ∈ H := hH hS (Finset.filter_subset _ _)
  have heq : T.image (fun a => (a, l)) = V := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp ha).2
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hV hp)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩, rfl⟩
  exact mem_horizontalPatterns.mpr ⟨l, T, hT, heq⟩

theorem singletonPatterns_subset_horizontal {H : Family α}
    (hH : singletonPatterns ⊆ H) :
    singletonPatterns ⊆ horizontalPatterns H := by
  intro W hW
  have hcard := mem_singletonPatterns.mp hW
  by_cases he : W = ∅
  · subst W
    exact mem_horizontalPatterns.mpr ⟨(false, 0), ∅,
      hH (mem_singletonPatterns.mpr (by simp)), by simp⟩
  · obtain ⟨⟨a, l⟩, hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have heq : W = {(a, l)} := by
      ext p
      exact ⟨fun h => Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard p h (a, l) hp),
        fun h => Finset.mem_singleton.mp h ▸ hp⟩
    subst W
    exact mem_horizontalPatterns.mpr ⟨l, {a}, hH (mem_singletonPatterns.mpr (by simp)), by simp⟩

/-- One edge in a bipartite circulant graph in a vertical column. -/
def verticalEdge (a x d : α) : Finset (PatternGround α) :=
  {(a, (false, x)), (a, (true, x + d))}

@[simp] theorem verticalEdge_card (a x d : α) : (verticalEdge a x d).card = 2 := by
  simp [verticalEdge]

@[simp] theorem mem_verticalEdge {a x d : α} {p : PatternGround α} :
    p ∈ verticalEdge a x d ↔ p = (a, (false, x)) ∨ p = (a, (true, x + d)) := by
  simp [verticalEdge]

theorem verticalEdge_injective {a x d a' x' d' : α}
    (h : verticalEdge a x d = verticalEdge a' x' d') : a = a' ∧ x = x' ∧ d = d' := by
  have hfalse : (a, (false, x)) ∈ verticalEdge a' x' d' := h ▸ (by simp)
  have htrue : (a, (true, x + d)) ∈ verticalEdge a' x' d' := h ▸ (by simp)
  have hf : a = a' ∧ x = x' := by simpa using hfalse
  have ht : a = a' ∧ x + d = x' + d' := by simpa using htrue
  exact ⟨hf.1, hf.2, add_left_cancel (hf.2 ▸ ht.2)⟩

def verticalEdges (D : Finset α) : Family (PatternGround α) :=
  Finset.univ.biUnion fun a => Finset.univ.biUnion fun x => D.image (verticalEdge a x)

@[simp] theorem mem_verticalEdges {D : Finset α} {W : Finset (PatternGround α)} :
    W ∈ verticalEdges D ↔ ∃ a x d, d ∈ D ∧ verticalEdge a x d = W := by
  simp [verticalEdges]

theorem verticalEdges_count_false (D : Finset α) (a x : α) :
    count (verticalEdges D) (a, (false, x)) = D.card := by
  unfold count
  symm
  apply Finset.card_bij (fun d _ => verticalEdge a x d)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨mem_verticalEdges.mpr ⟨a, x, d, hd, rfl⟩, by simp⟩
  · intro d hd e he h
    exact (verticalEdge_injective h).2.2
  · intro W hW
    obtain ⟨hW, hp⟩ := Finset.mem_filter.mp hW
    obtain ⟨a', x', d, hd, rfl⟩ := mem_verticalEdges.mp hW
    have heq : a = a' ∧ x = x' := by simpa using hp
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨d, hd, rfl⟩

theorem verticalEdges_count_true (D : Finset α) (a y : α) :
    count (verticalEdges D) (a, (true, y)) = D.card := by
  unfold count
  symm
  apply Finset.card_bij (fun d _ => verticalEdge a (y - d) d)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨mem_verticalEdges.mpr ⟨a, y - d, d, hd, rfl⟩, by simp⟩
  · intro d hd e he h
    exact (verticalEdge_injective h).2.2
  · intro W hW
    obtain ⟨hW, hp⟩ := Finset.mem_filter.mp hW
    obtain ⟨a', x', d, hd, rfl⟩ := mem_verticalEdges.mp hW
    have heq : a = a' ∧ y = x' + d := by simpa using hp
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨d, hd, by simp⟩

theorem verticalEdges_count (D : Finset α) (p : PatternGround α) :
    count (verticalEdges D) p = D.card := by
  obtain ⟨a, b, x⟩ := p
  cases b
  · exact verticalEdges_count_false D a x
  · exact verticalEdges_count_true D a x

theorem horizontal_vertical_disjoint (H : Family α) (D : Finset α) :
    Disjoint (horizontalPatterns H) (verticalEdges D) := by
  apply Finset.disjoint_left.mpr
  intro W hW hE
  obtain ⟨l, S, hS, rfl⟩ := mem_horizontalPatterns.mp hW
  obtain ⟨a, x, d, hd, heq⟩ := mem_verticalEdges.mp hE
  have hf : (a, (false, x)) ∈ S.image (fun a => (a, l)) := heq ▸ (by simp)
  have ht : (a, (true, x + d)) ∈ S.image (fun a => (a, l)) := heq ▸ (by simp)
  obtain ⟨b, hb, hbl⟩ := Finset.mem_image.mp hf
  obtain ⟨c, hc, hcl⟩ := Finset.mem_image.mp ht
  have h1 : l = (false, x) := congrArg Prod.snd hbl
  have h2 : l = (true, x + d) := congrArg Prod.snd hcl
  exact Bool.false_ne_true (congrArg Prod.fst (h1.symm.trans h2))

/-- Adding arbitrary two-element patterns to a downset containing all singletons
    preserves intersection closure. -/
theorem DownwardClosed.union_edges {γ : Type*} [DecidableEq γ] [Fintype γ]
    {H E : Family γ} (hH : DownwardClosed H) (hsingle : singletonPatterns ⊆ H)
    (hE : ∀ S ∈ E, S.card = 2) : IntersectionClosed (H ∪ E) := by
  intro S hS T hT
  rcases Finset.mem_union.mp hS with hS | hS
  · exact Finset.mem_union_left _ (hH hS Finset.inter_subset_left)
  · rcases Finset.mem_union.mp hT with hT | hT
    · exact Finset.mem_union_left _ (hH hT Finset.inter_subset_right)
    · by_cases heq : S ∩ T = S
      · rw [heq]
        exact Finset.mem_union_right _ hS
      · have hlt : (S ∩ T).card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, heq⟩)
        have hcard : (S ∩ T).card ≤ 1 := by rw [hE S hS] at hlt; omega
        exact Finset.mem_union_left _ (hsingle (mem_singletonPatterns.mpr hcard))

/-- Correct the small degree remainder on perpendicular bipartite edges. -/
theorem exists_exact_missing_degree (r : ℕ) (hr : 1 ≤ r)
    (hcap : r ≤ count (Finset.univ : Family α) 0) :
    ∃ K : Family (PatternGround α), IntersectionClosed K ∧ singletonPatterns ⊆ K ∧
      (∀ p, count K p = r) ∧
      (∀ S ∈ K, S.card ≤ max (Fintype.card α) 2) := by
  obtain ⟨H, hd, hs, hb, hle, hgap⟩ := exists_approximate_missing_degree r hr hcap
  let δ := r - count H 0
  have hδ : δ ≤ (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨D, hD, hDcard⟩ := Finset.exists_subset_card_eq hδ
  let K := horizontalPatterns H ∪ verticalEdges D
  have hsingle : singletonPatterns ⊆ horizontalPatterns H := singletonPatterns_subset_horizontal hb
  refine ⟨K, (horizontalPatterns_downward hd).union_edges hsingle ?_,
    fun S hS => Finset.mem_union_left _ (hsingle hS), ?_, ?_⟩
  · intro S hS
    obtain ⟨a, x, d, hd, rfl⟩ := mem_verticalEdges.mp hS
    exact verticalEdge_card a x d
  · intro p
    have hsum := count_union_add_count_inter (horizontalPatterns H) (verticalEdges D) p
    have hinter : horizontalPatterns H ∩ verticalEdges D = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (horizontal_vertical_disjoint H D)
    rw [hinter] at hsum
    have hzero : count (∅ : Family (PatternGround α)) p = 0 := by simp [count]
    rw [hzero, add_zero, verticalEdges_count] at hsum
    obtain ⟨a, l⟩ := p
    rw [horizontalPatterns_count, hs.count_eq a 0, hDcard] at hsum
    change count (horizontalPatterns H ∪ verticalEdges D) (a, l) = r
    omega
  · intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · obtain ⟨l, S, hS, rfl⟩ := mem_horizontalPatterns.mp hS
      have heq : (S.image fun a => (a, l)).card = S.card :=
        Finset.card_image_of_injective S (fun x y h => congrArg Prod.fst h)
      rw [heq]
      exact (Finset.card_le_univ S).trans (le_max_left _ _)
    · obtain ⟨a, x, d, hd, rfl⟩ := mem_verticalEdges.mp hS
      rw [verticalEdge_card]
      exact le_max_right _ _

/-- The number of missing patterns is bounded by their total incidence count. -/
theorem exists_bounded_missing_degree (r : ℕ)
    (hcap : r ≤ count (Finset.univ : Family α) 0) :
    ∃ K : Family (PatternGround α), IntersectionClosed K ∧ ∅ ∈ K ∧
      (∀ p, count K p = r) ∧ K.card ≤ 1 + 2 * (Fintype.card α) ^ 2 * r ∧
      (∀ S ∈ K, S.card ≤ max (Fintype.card α) 2) := by
  by_cases hr : r = 0
  · subst r
    refine ⟨{∅}, ?_, by simp, ?_, by simp, ?_⟩
    · intro S hS T hT
      simp only [Finset.mem_singleton] at hS hT ⊢
      simp [hS, hT]
    · intro p
      simp [count, Finset.filter_singleton]
    · intro S hS
      simp only [Finset.mem_singleton] at hS
      simp [hS]
  · obtain ⟨K, hk, hsingle, hcount, hsmall⟩ :=
      exists_exact_missing_degree r (Nat.one_le_iff_ne_zero.mpr hr) hcap
    refine ⟨K, hk, hsingle (mem_singletonPatterns.mpr (by simp)), hcount, ?_, hsmall⟩
    have h := card_le_one_add_sum_count K
    simp only [hcount, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    have hcard : Fintype.card (PatternGround α) = 2 * (Fintype.card α) ^ 2 := by
      simp only [PatternGround, Fintype.card_prod, Fintype.card_bool]
      ring
    rwa [hcard] at h

/-- On 2h² bits, every target degree up to 2^(h−1) has a small intersection-closed
    realization whose nonempty patterns occupy at most h bits. -/
theorem exists_missing_patterns (h r : ℕ) (hh : 2 ≤ h) (hr : r ≤ 2 ^ (h - 1)) :
    ∃ K : Family (PatternGround (ZMod h)), IntersectionClosed K ∧ ∅ ∈ K ∧
      (∀ p, count K p = r) ∧ K.card ≤ 1 + 2 * h ^ 2 * r ∧
      (∀ S ∈ K, S.card ≤ h) := by
  haveI : NeZero h := ⟨by omega⟩
  have hcap : r ≤ count (Finset.univ : Family (ZMod h)) 0 := by
    simpa only [count_univ, ZMod.card] using hr
  obtain ⟨K, hk, he, hc, hb, hs⟩ := exists_bounded_missing_degree (α := ZMod h) r hcap
  refine ⟨K, hk, he, hc, ?_, ?_⟩
  · simpa only [ZMod.card] using hb
  · intro S hS
    have hsmall := hs S hS
    simpa only [ZMod.card, max_eq_left hh] using hsmall

end Frankl
