import Frankl.RegularPower

/-! Products of varying finite families on disjoint copies of one ambient ground type. -/

noncomputable section

namespace Frankl

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

def varyingSource (S : ι → Family α) : Finset (ι → Finset α) := Fintype.piFinset S

def familyProduct (S : ι → Family α) : Family (ι × α) := (varyingSource S).image powerRow

@[simp] theorem familyProduct_card (S : ι → Family α) :
    (familyProduct S).card = ∏ j, (S j).card := by
  rw [familyProduct, Finset.card_image_of_injective _ powerRow_injective,
    varyingSource, Fintype.card_piFinset]

theorem UnionClosed.familyProduct {S : ι → Family α} (hS : ∀ j, UnionClosed (S j)) :
    UnionClosed (Frankl.familyProduct S) := by
  intro A hA B hB
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
  exact Finset.mem_image.mpr ⟨fun j => x j ∪ y j,
    Fintype.mem_piFinset.mpr (fun j => hS j (Fintype.mem_piFinset.mp hx j)
      (Fintype.mem_piFinset.mp hy j)), powerRow_union x y⟩

theorem card_varying_coordinate_condition (S : ι → Family α) (j : ι) (p : Finset α → Prop)
    [DecidablePred p] :
    ((varyingSource S).filter (fun x => p (x j))).card =
      ((S j).filter p).card * ∏ k ∈ Finset.univ.erase j, (S k).card := by
  have heq : (varyingSource S).filter (fun x => p (x j)) =
      Fintype.piFinset (Function.update S j ((S j).filter p)) := by
    rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ (Finset.filter_subset _ _)]
    ext x
    simp only [Finset.mem_filter, varyingSource, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨hx, hx j, hp⟩
    · rintro ⟨hx, _, hp⟩
      exact ⟨hx, hp⟩
  rw [heq, Fintype.card_piFinset]
  have hfun : (fun k => (Function.update S j ((S j).filter p) k).card) =
      Function.update (fun k => (S k).card) j ((S j).filter p).card := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]

@[simp] theorem count_familyProduct (S : ι → Family α) (j : ι) (i : α) :
    count (familyProduct S) (j, i) = count (S j) i * ∏ k ∈ Finset.univ.erase j, (S k).card := by
  unfold count familyProduct
  rw [Finset.filter_image]
  simp only [mem_powerRow]
  rw [Finset.card_image_of_injective _ powerRow_injective]
  exact card_varying_coordinate_condition S j (fun A => i ∈ A)

@[simp] theorem frequency_familyProduct {S : ι → Family α} (hS : ∀ j, (S j).Nonempty)
    (j : ι) (i : α) : frequency (familyProduct S) (j, i) = frequency (S j) i := by
  have hprod : (∏ k ∈ Finset.univ.erase j, ((S k).card : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact_mod_cast (hS k).card_pos.ne'
  have hcard : (∏ k : ι, ((S k).card : ℝ)) =
      (S j).card * ∏ k ∈ Finset.univ.erase j, ((S k).card : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun k => ((S k).card : ℝ)) (Finset.mem_univ j)).symm
  simp only [frequency, count_familyProduct, familyProduct_card, Nat.cast_mul, Nat.cast_prod]
  rw [hcard]
  exact mul_div_mul_right _ _ hprod

@[simp] theorem support_familyProduct {S : ι → Family α} (hS : ∀ j, (S j).Nonempty) :
    support (familyProduct S) = Finset.univ.biUnion (fun j => (support (S j)).image fun i => (j, i)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨A, hA, hp⟩ := mem_support.mp hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨i, mem_support.mpr ⟨x j, Fintype.mem_piFinset.mp hx j, hi'⟩, rfl⟩⟩
  · intro hp
    obtain ⟨j, hj, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨A, hA, hi⟩ := mem_support.mp hi'
    choose x hx using hS
    let y := Function.update x j A
    have hy : y ∈ varyingSource S := by
      apply Fintype.mem_piFinset.mpr
      intro k
      by_cases hk : k = j
      · subst k
        simpa only [y, Function.update_self] using hA
      · simpa only [y, Function.update_of_ne hk] using hx k
    exact mem_support.mpr ⟨powerRow y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      mem_powerRow.mpr (by simpa only [y, Function.update_self] using hi)⟩

/-- The product has exactly the sum of the active-column counts. -/
theorem support_familyProduct_card {S : ι → Family α} (hS : ∀ j, (S j).Nonempty) :
    (support (familyProduct S)).card = ∑ j, (support (S j)).card := by
  rw [support_familyProduct hS, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
  · intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro p hpj hpk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpj
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hpk
    exact hne (congrArg Prod.fst heq).symm

@[simp] theorem support_powerFamily {F : Family α} (hF : F.Nonempty) :
    support (powerFamily (ι := ι) F) = Finset.univ ×ˢ support F := by
  change support (familyProduct (fun _ : ι => F)) = _
  rw [support_familyProduct (fun _ => hF)]
  ext ⟨j, i⟩
  simp

theorem familyProduct_nonempty {S : ι → Family α} (hS : ∀ j, (S j).Nonempty) :
    (familyProduct S).Nonempty := by
  choose x hx using hS
  exact ⟨powerRow x, Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩⟩

theorem HasNonempty.powerFamily {F : Family α} (hF : HasNonempty F) [Nonempty ι] :
    HasNonempty (Frankl.powerFamily (ι := ι) F) := by
  rw [hasNonempty_iff, support_powerFamily hF.nonempty]
  exact Finset.Nonempty.product Finset.univ_nonempty (hasNonempty_iff.mp hF)

end Frankl
