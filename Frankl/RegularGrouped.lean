import Frankl.RegularOR

/-! Reindexing independent input copies and grouping mask coordinates into independent blocks. -/

noncomputable section

namespace Frankl

variable {α ι γ R L : Type*} [DecidableEq α]
    [DecidableEq ι] [Fintype ι] [DecidableEq γ] [Fintype γ]

/-- Reindexing the independent copies preserves every event count. -/
theorem card_source_reindex (F : Family α) (e : ι ≃ γ) (p : (γ → Finset α) → Prop)
    [DecidablePred p] :
    ((productSource (ι := ι) F).filter (fun x => p (fun j => x (e.symm j)))).card =
      ((productSource (ι := γ) F).filter p).card := by
  classical
  apply Finset.card_bij (fun x _ => fun j => x (e.symm j))
  · intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem_productSource.mpr (fun j => mem_productSource.mp hx _), hp⟩
  · intro x hx y hy h
    funext j
    have h' := congrFun h (e j)
    simpa only [e.symm_apply_apply] using h'
  · intro y hy
    obtain ⟨hy, hp⟩ := Finset.mem_filter.mp hy
    refine ⟨fun j => y (e j), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_productSource.mpr (fun j => mem_productSource.mp hy _)
    · have heq : (fun j => y (e (e.symm j))) = y :=
        funext (fun j => congrArg y (e.apply_symm_apply j))
      simpa only [heq] using hp
    · funext j
      exact congrArg y (e.apply_symm_apply j)

/-- Split one distinguished copy from the remaining independent choices. -/
theorem card_source_option_conditions (F : Family α) (p : Finset α → Prop) [DecidablePred p]
    (q : (ι → Finset α) → Prop) [DecidablePred q] :
    ((productSource (ι := Option ι) F).filter
      (fun x => p (x none) ∧ q (fun j => x (some j)))).card =
      (F.filter p).card * ((productSource (ι := ι) F).filter q).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_bij (fun x _ => (x none, fun j => x (some j)))
  · intro x hx
    obtain ⟨hx, hp, hq⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_productSource.mp hx none, hp⟩,
      Finset.mem_filter.mpr ⟨mem_productSource.mpr (fun j => mem_productSource.mp hx _), hq⟩⟩
  · intro x hx y hy h
    have h0 := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    funext j
    cases j with
    | none => exact h0
    | some j => exact congrFun hs j
  · rintro ⟨A, y⟩ hy
    obtain ⟨hA, hy⟩ := Finset.mem_product.mp hy
    obtain ⟨hA, hp⟩ := Finset.mem_filter.mp hA
    obtain ⟨hy, hq⟩ := Finset.mem_filter.mp hy
    let x : Option ι → Finset α := fun j => match j with | none => A | some j => y j
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, hp, hq⟩, rfl⟩
    apply mem_productSource.mpr
    intro j
    cases j with
    | none => exact hA
    | some j => exact mem_productSource.mp hy j

variable [DecidableEq R] [Fintype R] [DecidableEq L] [Fintype L]

/-- Curried independent blocks factor simultaneous block-event counts. -/
theorem card_source_block_conditions (F : Family α) (q : R → (L → Finset α) → Prop)
    [∀ r, DecidablePred (q r)] :
    ((productSource (ι := R × L) F).filter
      (fun x => ∀ r, q r (fun l => x (r, l)))).card =
      ∏ r : R, ((productSource (ι := L) F).filter (q r)).card := by
  classical
  rw [← Fintype.card_piFinset]
  apply Finset.card_bij (fun x _ => fun r l => x (r, l))
  · intro x hx
    obtain ⟨hx, hq⟩ := Finset.mem_filter.mp hx
    apply Fintype.mem_piFinset.mpr
    intro r
    exact Finset.mem_filter.mpr ⟨mem_productSource.mpr (fun l => mem_productSource.mp hx _), hq r⟩
  · intro x hx y hy h
    funext p
    exact congrFun (congrFun h p.1) p.2
  · intro y hy
    have hy' := Fintype.mem_piFinset.mp hy
    refine ⟨fun p => y p.1 p.2, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_productSource.mpr (fun p => mem_productSource.mp (Finset.mem_filter.mp (hy' p.1)).1 p.2)
    · intro r
      exact (Finset.mem_filter.mp (hy' r)).2

private theorem card_source_grouped_total (F : Family α) :
    (productSource (ι := Option (R × L)) F).card =
      F.card * ∏ _r : R, (productSource (ι := L) F).card := by
  simp only [productSource_card, Fintype.card_option, Fintype.card_prod,
    Finset.prod_const, Finset.card_univ]
  rw [Nat.mul_comm (Fintype.card R) (Fintype.card L), pow_succ, pow_mul]
  ring


/-- Uniform inputs on separate mask blocks are independent, together with the main copy. -/
theorem uniform_grouped_conditions (F : Family α) (p : Finset α → Prop) [DecidablePred p]
    (q : R → (L → Finset α) → Prop) [∀ r, DecidablePred (q r)] :
    (((productSource (ι := Option (R × L)) F).filter
      (fun x => p (x none) ∧ ∀ r, q r (fun l => x (some (r, l))))).card : ℝ) /
        (productSource (ι := Option (R × L)) F).card =
      (((F.filter p).card : ℝ) / F.card) *
        ∏ r : R, ((((productSource (ι := L) F).filter (q r)).card : ℝ) /
          (productSource (ι := L) F).card) := by
  have hnum := card_source_option_conditions (ι := R × L) F p
    (fun y => ∀ r, q r (fun l => y (r, l)))
  rw [hnum, card_source_block_conditions, card_source_grouped_total]
  simp only [Nat.cast_mul, Nat.cast_prod, Finset.prod_div_distrib]
  ring

/-- Exact probability of an absent main bit masked in every independent reading. -/
theorem uniform_all_masks {F : Family α} (hF : F.Nonempty) (i : α) (mask : L → Option α) :
    (((productSource (ι := Option (R × L)) F).filter
      (fun x => i ∉ x none ∧ ∀ r : R, readingPresent mask (fun l => x (some (r, l))))).card : ℝ) /
        (productSource (ι := Option (R × L)) F).card =
      (1 - frequency F i) * (1 - readingAbsenceProbability F mask) ^ Fintype.card R := by
  classical
  rw [uniform_grouped_conditions F (fun A => i ∉ A)
    (fun _r : R => fun y : L → Finset α => readingPresent mask y)]
  have habs : ((F.filter fun A => i ∉ A).card : ℝ) / F.card = 1 - frequency F i := by
    have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
    have hp := Finset.card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
    have hp' : (count F i : ℝ) + ((F.filter fun A => i ∉ A).card : ℝ) = F.card := by exact_mod_cast hp
    rw [show ((F.filter fun A => i ∉ A).card : ℝ) = (F.card : ℝ) - count F i by linarith,
      sub_div, div_self hN]
    rfl
  rw [habs]
  simp only [uniform_reading_presence hF, Finset.prod_const, Finset.card_univ]

/-- Masking every reading costs at most b^k when a single mask succeeds with probability ≤b. -/
theorem uniform_all_masks_le {F : Family α} (hF : F.Nonempty) (i : α) (mask : L → Option α)
    (b : ℝ) (hb : 1 - readingAbsenceProbability F mask ≤ b) :
    (((productSource (ι := Option (R × L)) F).filter
      (fun x => i ∉ x none ∧ ∀ r : R, readingPresent mask (fun l => x (some (r, l))))).card : ℝ) /
        (productSource (ι := Option (R × L)) F).card ≤ b ^ Fintype.card R := by
  classical
  rw [uniform_all_masks hF]
  have hm : 0 ≤ 1 - readingAbsenceProbability F mask := by
    rw [← uniform_reading_presence hF]
    positivity
  have hb0 : 0 ≤ b := hm.trans hb
  have hmain0 : 0 ≤ 1 - frequency F i := sub_nonneg.mpr (frequency_le_one F i)
  have hmain1 : 1 - frequency F i ≤ 1 := by linarith [frequency_nonneg F i]
  have hp : (1 - readingAbsenceProbability F mask) ^ Fintype.card R ≤ b ^ Fintype.card R := by
    gcongr
  calc
    _ ≤ (1 - frequency F i) * b ^ Fintype.card R := mul_le_mul_of_nonneg_left hp hmain0
    _ ≤ 1 * b ^ Fintype.card R := mul_le_mul_of_nonneg_right hmain1 (pow_nonneg hb0 _)
    _ = _ := one_mul _

end Frankl
