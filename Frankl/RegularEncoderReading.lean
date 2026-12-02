import Frankl.RegularGrouped

/-! Independent mask blocks for all main copies, obtained by permuting a distinguished slot. -/

noncomputable section

namespace Frankl

variable {α ι γ R L : Type*} [DecidableEq α]
    [DecidableEq ι] [Fintype ι] [DecidableEq γ] [Fintype γ]

/-- Moving the input-copy labels moves an OR reading in the opposite direction. -/
theorem readingPresent_reindex (e : ι ≃ γ) (r : ι → Option α) (x : γ → Finset α) :
    readingPresent (fun j => r (e.symm j)) x ↔ readingPresent r (fun j => x (e j)) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e.symm j, ?_⟩
    simpa only [e.apply_symm_apply] using hj
  · rintro ⟨j, hj⟩
    refine ⟨e j, ?_⟩
    simpa only [e.symm_apply_apply] using hj

theorem readingAbsenceProbability_reindex (F : Family α) (e : ι ≃ γ) (r : ι → Option α) :
    readingAbsenceProbability F (fun j => r (e.symm j)) = readingAbsenceProbability F r := by
  unfold readingAbsenceProbability
  exact e.symm.prod_comp (fun j : ι => match r j with | none => (1 : ℝ) | some i => 1 - frequency F i)

variable [DecidableEq R] [Fintype R] [DecidableEq L] [Fintype L]

abbrev EncoderCopies (R L : Type*) := Option (R × L)

/-- One main bit together with the mask in a single perpendicular input block. -/
def referenceReading (i : α) (mask : L → Option α) (r : R) : EncoderCopies R L → Option α
  | none => some i
  | some (s, l) => if s = r then mask l else none

theorem referenceReading_present (i : α) (mask : L → Option α) (r : R)
    (x : EncoderCopies R L → Finset α) :
    readingPresent (referenceReading i mask r) x ↔
      i ∈ x none ∨ readingPresent mask (fun l => x (some (r, l))) := by
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | none => exact Or.inl hj
    | some p =>
      obtain ⟨s, l⟩ := p
      by_cases hsr : s = r
      · subst s
        exact Or.inr ⟨l, by simpa [referenceReading] using hj⟩
      · simp [referenceReading, hsr] at hj
  · rintro (hi | ⟨l, hl⟩)
    · exact ⟨none, hi⟩
    · exact ⟨some (r, l), by simpa [referenceReading] using hl⟩

theorem referenceReading_absence (F : Family α) (i : α) (mask : L → Option α) (r : R) :
    readingAbsenceProbability F (referenceReading i mask r) =
      (1 - frequency F i) * readingAbsenceProbability F mask := by
  unfold readingAbsenceProbability
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  change (1 - frequency F i) * (∏ s : R, ∏ l : L,
    match (if s = r then mask l else none) with | none => (1 : ℝ) | some i => 1 - frequency F i) = _
  congr 1
  rw [Finset.prod_eq_single r]
  · simp only [ite_true]
    rfl
  · intro s hs hsr
    simp [hsr]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

/-- Place the reference main slot at the desired main copy. -/
def copyPermutation (x : EncoderCopies R L) : EncoderCopies R L ≃ EncoderCopies R L :=
  Equiv.swap none x

@[simp] theorem copyPermutation_none (x : EncoderCopies R L) : copyPermutation x none = x :=
  Equiv.swap_apply_left _ _

/-- An absent main bit whose independent mask blocks all produce a present reading. -/
def maskBad (i : α) (mask : L → Option α) (e : EncoderCopies R L ≃ EncoderCopies R L)
    (x : EncoderCopies R L → Finset α) : Prop :=
  i ∉ x (e none) ∧ ∀ r : R, readingPresent mask (fun l => x (e (some (r, l))))

instance maskBadDecidable (i : α) (mask : L → Option α)
    (e : EncoderCopies R L ≃ EncoderCopies R L) (x : EncoderCopies R L → Finset α) :
    Decidable (maskBad i mask e x) := by
  unfold maskBad
  infer_instance

/-- Permuting the copy labels preserves the exponential all-masks failure bound. -/
theorem uniform_maskBad_le {F : Family α} (hF : F.Nonempty) (i : α) (mask : L → Option α)
    (e : EncoderCopies R L ≃ EncoderCopies R L) (b : ℝ)
    (hb : 1 - readingAbsenceProbability F mask ≤ b) :
    (((productSource (ι := EncoderCopies R L) F).filter (maskBad i mask e)).card : ℝ) /
      (productSource (ι := EncoderCopies R L) F).card ≤ b ^ Fintype.card R := by
  classical
  let p : (EncoderCopies R L → Finset α) → Prop := fun x =>
    i ∉ x none ∧ ∀ r : R, readingPresent mask (fun l => x (some (r, l)))
  have hcard := card_source_reindex F e.symm p
  have heq : ((productSource (ι := EncoderCopies R L) F).filter (maskBad i mask e)).card =
      ((productSource (ι := EncoderCopies R L) F).filter p).card := by
    have hfilter : (productSource (ι := EncoderCopies R L) F).filter (maskBad i mask e) =
        (productSource (ι := EncoderCopies R L) F).filter (fun x => p (fun j => x (e j))) := by
      ext x
      simp only [Finset.mem_filter, maskBad, p]
    rw [hfilter]
    simpa only [Equiv.symm_symm] using hcard
  rw [heq]
  exact uniform_all_masks_le hF i mask b hb

end Frankl
