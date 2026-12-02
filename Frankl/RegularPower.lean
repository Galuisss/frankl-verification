import Frankl.RegularConstructions

/-! Finite products and exact independent-event counts for uniform inputs. -/

noncomputable section

namespace Frankl

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

/-- Independent choices of one member of F for each copy. -/
def productSource (F : Family α) : Finset (ι → Finset α) := Fintype.piFinset fun _ => F

@[simp] theorem mem_productSource {F : Family α} {x : ι → Finset α} :
    x ∈ productSource F ↔ ∀ j, x j ∈ F := by simp [productSource]

@[simp] theorem productSource_card (F : Family α) :
    (productSource (ι := ι) F).card = F.card ^ Fintype.card ι := by
  simp [productSource, Fintype.card_piFinset]

/-- The disjoint union of the chosen input rows. -/
def powerRow (x : ι → Finset α) : Finset (ι × α) :=
  Finset.univ.biUnion fun j => (x j).image fun i => (j, i)

@[simp] theorem mem_powerRow {x : ι → Finset α} {j : ι} {i : α} :
    (j, i) ∈ powerRow x ↔ i ∈ x j := by
  constructor
  · intro h
    obtain ⟨k, hk, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp ha
    have hkj : k = j := congrArg Prod.fst heq
    have hai : a = i := congrArg Prod.snd heq
    simpa only [hkj, hai] using ha
  · intro h
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, h, rfl⟩⟩

theorem powerRow_injective : Function.Injective (powerRow : (ι → Finset α) → Finset (ι × α)) := by
  intro x y h
  funext j
  ext i
  have hp := Finset.ext_iff.mp h (j, i)
  simpa only [mem_powerRow] using hp

/-- Arbitrarily many disjoint copies of a finite family. -/
def powerFamily (F : Family α) : Family (ι × α) := (productSource F).image powerRow

@[simp] theorem powerFamily_card (F : Family α) :
    (powerFamily (ι := ι) F).card = F.card ^ Fintype.card ι := by
  simp only [powerFamily, Finset.card_image_of_injective _ powerRow_injective, productSource_card]

theorem powerRow_union (x y : ι → Finset α) :
    powerRow (fun j => x j ∪ y j) = powerRow x ∪ powerRow y := by
  ext ⟨j, i⟩
  simp only [mem_powerRow, Finset.mem_union]

theorem UnionClosed.powerFamily {F : Family α} (hF : UnionClosed F) :
    UnionClosed (Frankl.powerFamily (ι := ι) F) := by
  intro A hA B hB
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
  exact Finset.mem_image.mpr ⟨fun j => x j ∪ y j,
    mem_productSource.mpr (fun j => hF (mem_productSource.mp hx j) (mem_productSource.mp hy j)),
    powerRow_union x y⟩

/-- The exact product formula for simultaneous conditions on independent input copies. -/
theorem card_product_conditions (F : Family α) (p : ι → Finset α → Prop)
    [∀ j, DecidablePred (p j)] :
    ((productSource F).filter (fun x => ∀ j, p j (x j))).card =
      ∏ j : ι, (F.filter (p j)).card := by
  have heq : (productSource F).filter (fun x => ∀ j, p j (x j)) =
      Fintype.piFinset (fun j => F.filter (p j)) := by
    ext x
    simp only [Finset.mem_filter, mem_productSource, Fintype.mem_piFinset]
    simp only [forall_and]
  rw [heq, Fintype.card_piFinset]

/-- The same product formula expressed as ordinary uniform probabilities. -/
theorem uniform_product_conditions (F : Family α) (p : ι → Finset α → Prop)
    [∀ j, DecidablePred (p j)] :
    (((productSource F).filter (fun x => ∀ j, p j (x j))).card : ℝ) /
        (productSource (ι := ι) F).card =
      ∏ j : ι, ((F.filter (p j)).card : ℝ) / F.card := by
  rw [card_product_conditions, productSource_card]
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Finset.prod_div_distrib]
  simp

theorem card_source_coordinate_condition (F : Family α) (j : ι) (p : Finset α → Prop)
    [DecidablePred p] :
    ((productSource F).filter (fun x => p (x j))).card =
      (F.filter p).card * F.card ^ (Fintype.card ι - 1) := by
  have heq : (productSource F).filter (fun x => p (x j)) =
      Fintype.piFinset (Function.update (fun _ : ι => F) j (F.filter p)) := by
    rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ (Finset.filter_subset _ _)]
    ext x
    simp only [Finset.mem_filter, mem_productSource, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨hx, hx j, hp⟩
    · rintro ⟨hx, _, hp⟩
      exact ⟨hx, hp⟩
  rw [heq, Fintype.card_piFinset]
  have hfun : (fun k => (Function.update (fun _ : ι => F) j (F.filter p) k).card) =
      Function.update (fun _ : ι => F.card) j (F.filter p).card := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, Finset.sdiff_singleton_eq_erase,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]

@[simp] theorem count_powerFamily (F : Family α) (j : ι) (i : α) :
    count (powerFamily (ι := ι) F) (j, i) = count F i * F.card ^ (Fintype.card ι - 1) := by
  unfold count powerFamily
  rw [Finset.filter_image]
  simp only [mem_powerRow]
  rw [Finset.card_image_of_injective _ powerRow_injective]
  exact card_source_coordinate_condition F j (fun A => i ∈ A)

@[simp] theorem frequency_powerFamily {F : Family α} (hF : F.Nonempty) (j : ι) (i : α) :
    frequency (powerFamily (ι := ι) F) (j, i) = frequency F i := by
  have hn : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hcard : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  simp only [frequency, count_powerFamily, powerFamily_card, Nat.cast_mul, Nat.cast_pow]
  conv_lhs => rhs; rw [hcard, pow_succ]
  rw [mul_comm ((F.card : ℝ) ^ (Fintype.card ι - 1))]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hn)

end Frankl
