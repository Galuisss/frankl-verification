import Frankl.RegularOR

/-! Realize a finite marker multiplicity vector as independent padded mask slots. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α] {m d : ℕ}

abbrev MarkerSlots (a : Fin m → ℕ) := Σ j : Fin m, Fin (a j)

@[simp] theorem markerSlots_card (a : Fin m → ℕ) :
    Fintype.card (MarkerSlots a) = ∑ j, a j := by simp [MarkerSlots, Fintype.card_sigma]

/-- Put the used marker slots beside enough unused slots to reach a common length. -/
def paddedSlotEquiv (a : Fin m → ℕ) (hd : Fintype.card (MarkerSlots a) ≤ d) :
    Fin d ≃ MarkerSlots a ⊕ Fin (d - Fintype.card (MarkerSlots a)) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega)

def scheduleMask (a : Fin m → ℕ) (markers : Fin m → α)
    (hd : Fintype.card (MarkerSlots a) ≤ d) : Fin d → Option α :=
  fun l => match paddedSlotEquiv a hd l with | .inl s => some (markers s.1) | .inr _ => none

/-- Padding contributes factors one; every used slot contributes its marker's absence. -/
theorem scheduleMask_absence (F : Family α) (a : Fin m → ℕ) (markers : Fin m → α)
    (hd : Fintype.card (MarkerSlots a) ≤ d) :
    readingAbsenceProbability F (scheduleMask a markers hd) =
      ∏ j, (1 - frequency F (markers j)) ^ a j := by
  unfold readingAbsenceProbability
  let f : MarkerSlots a ⊕ Fin (d - Fintype.card (MarkerSlots a)) → ℝ :=
    fun z => match z with | .inl s => 1 - frequency F (markers s.1) | .inr _ => 1
  have heq : (∏ l : Fin d, match scheduleMask a markers hd l with
      | none => (1 : ℝ) | some i => 1 - frequency F i) = ∏ z, f z := by
    convert (paddedSlotEquiv a hd).prod_comp f using 1
    apply Finset.prod_congr rfl
    intro l hl
    dsimp only [scheduleMask, f]
    cases paddedSlotEquiv a hd l <;> rfl
  apply heq.trans
  rw [Fintype.prod_sum_type]
  simp only [f, Finset.prod_const_one, mul_one]
  rw [Fintype.prod_sigma]
  simp

/-- Absence weights add in the logarithmic parametrization. -/
theorem scheduleMask_absence_exp (F : Family α) (a : Fin m → ℕ) (markers : Fin m → α)
    (hd : Fintype.card (MarkerSlots a) ≤ d) (w : Fin m → ℝ)
    (hw : ∀ j, 1 - frequency F (markers j) = Real.exp (-w j)) :
    readingAbsenceProbability F (scheduleMask a markers hd) =
      Real.exp (-∑ j, (a j : ℝ) * w j) := by
  rw [scheduleMask_absence]
  simp only [hw, ← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  simp [mul_neg, Finset.sum_neg_distrib]

end Frankl
