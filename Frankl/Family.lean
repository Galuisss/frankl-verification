import Mathlib

/-! Finite union-closed families and their ordinary, uniform frequencies. -/

noncomputable section

namespace Frankl

abbrev Family (α : Type*) := Finset (Finset α)

variable {α : Type*} [DecidableEq α]

/-- Closure under binary unions. -/
def UnionClosed (F : Family α) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → A ∪ B ∈ F

/-- The actual ground set of a finite family. -/
def support (F : Family α) : Finset α := F.biUnion id

@[simp] theorem mem_support {F : Family α} {i : α} :
    i ∈ support F ↔ ∃ A ∈ F, i ∈ A := by simp [support]

/-- Number of members containing an element. -/
def count (F : Family α) (i : α) : ℕ := (F.filter fun A => i ∈ A).card

/-- Ordinary frequency for the uniform law on the distinct members. -/
def frequency (F : Family α) (i : α) : ℝ := (count F i : ℝ) / F.card

/-- The family contains a nonempty member. -/
def HasNonempty (F : Family α) : Prop := ∃ A ∈ F, A.Nonempty

/-- Every element of the actual ground set has the same incidence count. -/
def Regular (F : Family α) : Prop :=
  ∀ ⦃i⦄, i ∈ support F → ∀ ⦃j⦄, j ∈ support F → count F i = count F j

/-- Distinct elements have distinct incidence columns. -/
def Separating (F : Family α) : Prop :=
  ∀ ⦃i⦄, i ∈ support F → ∀ ⦃j⦄, j ∈ support F →
    (∀ A ∈ F, i ∈ A ↔ j ∈ A) → i = j

/-- A specified common frequency. -/
def HasFrequency (F : Family α) (b : ℝ) : Prop :=
  ∀ i ∈ support F, frequency F i = b

/-- A maximum incidence count, with value zero for an empty ground set. -/
def maxCount (F : Family α) : ℕ := (support F).sup (count F)

/-- The maximum ordinary frequency. -/
def maxFrequency (F : Family α) : ℝ := (maxCount F : ℝ) / F.card

theorem hasNonempty_iff {F : Family α} : HasNonempty F ↔ (support F).Nonempty := by
  simp only [HasNonempty, Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨A, hA, hne⟩
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact Finset.ne_empty_of_mem (mem_support.mpr ⟨A, hA, hi⟩)
  · intro h
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨A, hA, hi⟩ := mem_support.mp hi
    exact ⟨A, hA, Finset.ne_empty_of_mem hi⟩

theorem HasNonempty.nonempty {F : Family α} (hF : HasNonempty F) : F.Nonempty := by
  obtain ⟨A, hA, _⟩ := hF
  exact ⟨A, hA⟩

theorem count_le_card (F : Family α) (i : α) : count F i ≤ F.card :=
  Finset.card_filter_le _ _

theorem count_pos_iff {F : Family α} {i : α} : 0 < count F i ↔ i ∈ support F := by
  simp [count, Finset.card_pos, Finset.Nonempty]

@[simp] theorem count_eq_zero_of_not_mem {F : Family α} {i : α}
    (hi : i ∉ support F) : count F i = 0 := by
  exact Nat.eq_zero_of_not_pos (by simpa only [count_pos_iff] using hi)

theorem frequency_nonneg (F : Family α) (i : α) : 0 ≤ frequency F i := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem frequency_le_one (F : Family α) (i : α) : frequency F i ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast count_le_card F i) (Nat.cast_nonneg _)

theorem frequency_pos {F : Family α} {i : α} (hi : i ∈ support F) :
    0 < frequency F i := by
  have hc := count_pos_iff.mpr hi
  have hF : 0 < F.card := lt_of_lt_of_le hc (count_le_card F i)
  exact div_pos (by exact_mod_cast hc) (by exact_mod_cast hF)

theorem count_le_maxCount {F : Family α} {i : α} (hi : i ∈ support F) :
    count F i ≤ maxCount F := Finset.le_sup hi

theorem maxCount_le_card (F : Family α) : maxCount F ≤ F.card := by
  exact Finset.sup_le fun i _ => count_le_card F i

theorem frequency_le_maxFrequency {F : Family α} {i : α} (hi : i ∈ support F) :
    frequency F i ≤ maxFrequency F := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_le_maxCount hi)
    (Nat.cast_nonneg _)

theorem maxFrequency_nonneg (F : Family α) : 0 ≤ maxFrequency F := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem maxFrequency_le_one (F : Family α) : maxFrequency F ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast maxCount_le_card F) (Nat.cast_nonneg _)

theorem Regular.frequency_eq {F : Family α} (hF : Regular F)
    {i j : α} (hi : i ∈ support F) (hj : j ∈ support F) :
    frequency F i = frequency F j := by
  unfold frequency
  rw [hF hi hj]

theorem HasFrequency.regular {F : Family α} {b : ℝ}
    (hb : HasFrequency F b) : Regular F := by
  intro i hi j hj
  have h := (hb i hi).trans (hb j hj).symm
  have hF : F.card ≠ 0 := by
    have hc := count_pos_iff.mpr hi
    exact Nat.ne_of_gt (lt_of_lt_of_le hc (count_le_card F i))
  apply Nat.cast_injective (R := ℝ)
  exact (div_left_inj' (by exact_mod_cast hF)).mp h

/-- A nonempty finite union-closed family contains the union of all its members. -/
theorem UnionClosed.support_mem {F : Family α} (hF : UnionClosed F) (hn : F.Nonempty) :
    support F ∈ F := by
  obtain ⟨A, hA⟩ := hn
  have fold : ∀ s : Family α, s ⊆ F → ∀ B ∈ F, B ∪ support s ∈ F := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [support]
    | @insert C s hC ih =>
      intro hs B hB
      have hCF : C ∈ F := hs (Finset.mem_insert_self _ _)
      have hsF : s ⊆ F := fun D hD => hs (Finset.mem_insert_of_mem hD)
      have hBC : B ∪ C ∈ F := hF hB hCF
      have h := ih hsF (B ∪ C) hBC
      simpa [support, Finset.biUnion_insert, Finset.union_assoc] using h
  have h := fold F (fun _ h => h) A hA
  have hsub : A ⊆ support F := fun i hi => mem_support.mpr ⟨A, hA, hi⟩
  simpa only [Finset.union_eq_right.mpr hsub] using h

theorem count_union_add_count_inter (F G : Family α) (i : α) :
    count (F ∪ G) i + count (F ∩ G) i = count F i + count G i := by
  simpa only [count, Finset.filter_union, Finset.filter_inter_distrib] using
    Finset.card_union_add_card_inter (F.filter fun A => i ∈ A) (G.filter fun A => i ∈ A)

/-- The maximum frequency is attained by an element of a nonempty ground set. -/
theorem exists_frequency_eq_max {F : Family α} (hn : HasNonempty F) :
    ∃ i ∈ support F, frequency F i = maxFrequency F := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (support F) (hasNonempty_iff.mp hn) (count F)
  exact ⟨i, hi, by unfold frequency maxFrequency maxCount; rw [heq]⟩

theorem HasFrequency.maxFrequency_eq {F : Family α} {b : ℝ}
    (hb : HasFrequency F b) (hn : HasNonempty F) : maxFrequency F = b := by
  obtain ⟨i, hi, heq⟩ := exists_frequency_eq_max hn
  exact heq.symm.trans (hb i hi)

/-- A regular family has a specified common frequency at its maximum. -/
theorem Regular.hasFrequency {F : Family α} (hr : Regular F) (hn : HasNonempty F) :
    HasFrequency F (maxFrequency F) := by
  obtain ⟨i, hi, heq⟩ := exists_frequency_eq_max hn
  intro j hj
  exact (hr.frequency_eq hj hi).trans heq

/-- Double-count incidences between elements and members. -/
theorem sum_count_eq_sum_card [Fintype α] (F : Family α) :
    ∑ i : α, count F i = ∑ A ∈ F, A.card := by
  simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Every nonempty member contributes at least one incidence. -/
theorem card_le_one_add_sum_count [Fintype α] (F : Family α) :
    F.card ≤ 1 + ∑ i : α, count F i := by
  rw [sum_count_eq_sum_card]
  by_cases hempty : (∅ : Finset α) ∈ F
  · have hcard : (F.erase ∅).card + 1 = F.card := Finset.card_erase_add_one hempty
    have hle : (F.erase ∅).card ≤ ∑ A ∈ F.erase ∅, A.card := by
      calc
        _ = ∑ _A ∈ F.erase ∅, (1 : ℕ) := by simp
        _ ≤ ∑ A ∈ F.erase ∅, A.card := by
          apply Finset.sum_le_sum
          intro A hA
          exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1)
    have hsum : ∑ A ∈ F.erase ∅, A.card = ∑ A ∈ F, A.card := by
      exact Finset.sum_erase F (by simp)
    omega
  · have hle : F.card ≤ ∑ A ∈ F, A.card := by
      calc
        _ = ∑ _A ∈ F, (1 : ℕ) := by simp
        _ ≤ ∑ A ∈ F, A.card := by
          apply Finset.sum_le_sum
          intro A hA
          have hne : A ≠ ∅ := fun h => hempty (h ▸ hA)
          exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega

/-- Exactly half of all subsets contain a specified element. -/
theorem count_univ [Fintype α] (i : α) :
    count (Finset.univ : Family α) i = 2 ^ (Fintype.card α - 1) := by
  classical
  have heq : ((Finset.univ.erase i).powerset).card = count (Finset.univ : Family α) i := by
    unfold count
    apply Finset.card_bij (fun S _ => insert i S)
    · intro S hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro S hS T hT h
      have hSi : i ∉ S := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hi)).1 rfl
      have hTi : i ∉ T := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hi)).1 rfl
      have h' := congrArg (fun A => A.erase i) h
      simpa [Finset.erase_insert, hSi, hTi] using h'
    · intro A hA
      obtain ⟨_, hi⟩ := Finset.mem_filter.mp hA
      refine ⟨A.erase i, Finset.mem_powerset.mpr ?_, Finset.insert_erase hi⟩
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
  rw [← heq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

end Frankl
