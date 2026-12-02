import Frankl.RegularEncoderReading

/-! Repeated OR readings, decoding, and the uniform-image frequency estimate. -/

noncomputable section

namespace Frankl

variable {α R L : Type*} [DecidableEq α] [DecidableEq R] [Fintype R] [DecidableEq L] [Fintype L]

abbrev EncoderOutput (F : Family α) (R L : Type*) := EncoderCopies R L × (support F) × R

def encoderReadings (F : Family α) (masks : (support F) → L → Option α)
    (p : EncoderOutput F R L) : EncoderCopies R L → Option α :=
  fun j => referenceReading p.2.1.val (masks p.2.1) p.2.2 ((copyPermutation p.1).symm j)

def encoderImage (F : Family α) (masks : (support F) → L → Option α) : Family (EncoderOutput F R L) :=
  orImage F (encoderReadings F masks)

/-- Decode each original bit by the AND of its repeated readings. -/
def encoderDecode (F : Family α) (A : Finset (EncoderOutput F R L)) :
    EncoderCopies R L → Finset α := by
  classical
  exact fun x => ((support F).attach.filter fun i => ∀ r, (x, i, r) ∈ A).image Subtype.val

@[simp] theorem encoderReading_present (F : Family α) (masks : (support F) → L → Option α)
    (x : EncoderCopies R L) (i : support F) (r : R) (z : EncoderCopies R L → Finset α) :
    readingPresent (encoderReadings F masks (x, i, r)) z ↔
      i.val ∈ z x ∨ readingPresent (masks i) (fun l => z (copyPermutation x (some (r, l)))) := by
  unfold encoderReadings
  rw [readingPresent_reindex, referenceReading_present, copyPermutation_none]

@[simp] theorem encoderReading_absence (F : Family α) (masks : (support F) → L → Option α)
    (x : EncoderCopies R L) (i : support F) (r : R) :
    readingAbsenceProbability F (encoderReadings F masks (x, i, r)) =
      (1 - frequency F i.val) * readingAbsenceProbability F (masks i) := by
  unfold encoderReadings
  rw [readingAbsenceProbability_reindex, referenceReading_absence]

@[simp] theorem mem_encoderDecode (F : Family α) (A : Finset (EncoderOutput F R L))
    (x : EncoderCopies R L) (i : support F) :
    i.val ∈ encoderDecode F A x ↔ ∀ r, (x, i, r) ∈ A := by
  classical
  constructor
  · intro hi
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
    have hji : j = i := Subtype.ext heq
    subst j
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩, rfl⟩

theorem encoderDecode_subset (F : Family α) (A : Finset (EncoderOutput F R L))
    (x : EncoderCopies R L) : encoderDecode F A x ⊆ support F := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact j.2

/-- A decoding error requires an absent main bit masked in every reading. -/
theorem encoder_decoding_failure {F : Family α} (masks : (support F) → L → Option α)
    (z : EncoderCopies R L → Finset α) (hz : z ∈ productSource F)
    (hfail : encoderDecode F (orRow (encoderReadings F masks) z) ≠ z) :
    ∃ x : EncoderCopies R L, ∃ i : support F, maskBad i.val (masks i) (copyPermutation x) z := by
  classical
  by_contra hbad
  apply hfail
  funext x
  ext a
  constructor
  · intro ha
    have hground := encoderDecode_subset F (orRow (encoderReadings F masks) z) x ha
    let i : support F := ⟨a, hground⟩
    have hread : ∀ r, (x, i, r) ∈ orRow (encoderReadings F masks) z :=
      (mem_encoderDecode F _ x i).mp ha
    by_contra habs
    apply hbad
    refine ⟨x, i, ?_⟩
    constructor
    · simpa only [copyPermutation_none] using habs
    · intro r
      have hr := hread r
      rw [mem_orRow, encoderReading_present] at hr
      exact hr.resolve_left habs
  · intro ha
    have hground : a ∈ support F := mem_support.mpr ⟨z x, mem_productSource.mp hz x, ha⟩
    let i : support F := ⟨a, hground⟩
    apply (mem_encoderDecode F _ x i).mpr
    intro r
    rw [mem_orRow, encoderReading_present]
    exact Or.inl ha

/-- Union bound over all original bits gives an exponentially small decoder failure fraction. -/
theorem encoder_failure_probability_le {F : Family α} (hF : F.Nonempty)
    (masks : (support F) → L → Option α) (b : ℝ)
    (hb : ∀ i, 1 - readingAbsenceProbability F (masks i) ≤ b) :
    (((productSource (ι := EncoderCopies R L) F).filter
      (fun z => encoderDecode F (orRow (encoderReadings F masks) z) ≠ z)).card : ℝ) /
        (productSource (ι := EncoderCopies R L) F).card ≤
      (Fintype.card (EncoderCopies R L) : ℝ) * (support F).card * b ^ Fintype.card R := by
  classical
  let S := productSource (ι := EncoderCopies R L) F
  let bad := fun p : EncoderCopies R L × (support F) => maskBad p.2.val (masks p.2) (copyPermutation p.1)
  have hsub : S.filter (fun z => encoderDecode F (orRow (encoderReadings F masks) z) ≠ z) ⊆
      Finset.univ.biUnion (fun p : EncoderCopies R L × (support F) => S.filter (bad p)) := by
    intro z hz
    obtain ⟨hz, hfail⟩ := Finset.mem_filter.mp hz
    obtain ⟨x, i, hbad⟩ := encoder_decoding_failure masks z hz hfail
    exact Finset.mem_biUnion.mpr ⟨(x, i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hz, hbad⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcast : ((S.filter fun z => encoderDecode F (orRow (encoderReadings F masks) z) ≠ z).card : ℝ) ≤
      ∑ p : EncoderCopies R L × (support F), ((S.filter (bad p)).card : ℝ) := by exact_mod_cast hcard
  apply (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg S.card)).trans
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _p : EncoderCopies R L × (support F), b ^ Fintype.card R := by
      apply Finset.sum_le_sum
      intro p hp
      exact uniform_maskBad_le hF p.2.val (masks p.2) (copyPermutation p.1) b (hb p.2)
    _ = _ := by simp [Fintype.card_prod]

/-- The output family is union-closed. -/
theorem UnionClosed.encoderImage {F : Family α} (hF : UnionClosed F)
    (masks : (support F) → L → Option α) : UnionClosed (Frankl.encoderImage (R := R) F masks) :=
  hF.orImage _

theorem encoderImage_hasNonempty {F : Family α} (hF : HasNonempty F) [Nonempty R]
    (masks : (support F) → L → Option α) : HasNonempty (encoderImage (R := R) F masks) := by
  classical
  obtain ⟨A, hA, a, ha⟩ := hF
  let i : support F := ⟨a, mem_support.mpr ⟨A, hA, ha⟩⟩
  obtain ⟨r⟩ := ‹Nonempty R›
  let z : EncoderCopies R L → Finset α := fun _ => A
  have hz : z ∈ productSource F := mem_productSource.mpr (fun _ => hA)
  refine ⟨orRow (encoderReadings F masks) z, Finset.mem_image.mpr ⟨z, hz, rfl⟩,
    ⟨(none, i, r), ?_⟩⟩
  rw [mem_orRow, encoderReading_present]
  exact Or.inl ha

/-- Repetition multiplies the number of columns by the number of copies and readings. -/
theorem encoderImage_support_card_le (F : Family α) (masks : (support F) → L → Option α) :
    (support (encoderImage (R := R) F masks)).card ≤
      Fintype.card (EncoderCopies R L) * (support F).card * Fintype.card R := by
  have h := Finset.card_le_univ (support (encoderImage (R := R) F masks))
  simpa only [EncoderOutput, Fintype.card_prod, Fintype.card_coe, mul_assoc] using h

theorem log_encoderImage_card_le {F : Family α} (hF : HasNonempty F) [Nonempty R]
    (masks : (support F) → L → Option α) :
    Real.log ((encoderImage (R := R) F masks).card : ℝ) ≤
      Fintype.card (EncoderCopies R L) * Real.log F.card := by
  have hp : 0 < ((encoderImage (R := R) F masks).card : ℝ) := by
    exact_mod_cast (encoderImage_hasNonempty hF masks).nonempty.card_pos
  have hcard : ((encoderImage (R := R) F masks).card : ℝ) ≤
      (productSource (ι := EncoderCopies R L) F).card := by exact_mod_cast Finset.card_image_le
  have h := Real.log_le_log hp hcard
  simpa only [productSource_card, Nat.cast_pow, Real.log_pow] using h

/-- The uniform image frequencies are within the decoder error of their calibrated values. -/
theorem encoderImage_frequency_error {F : Family α} (hF : F.Nonempty)
    (masks : (support F) → L → Option α) (b : ℝ)
    (hb : ∀ i, 1 - readingAbsenceProbability F (masks i) ≤ b)
    (p : EncoderOutput F R L) :
    |frequency (encoderImage F masks) p -
        (1 - (1 - frequency F p.2.1.val) * readingAbsenceProbability F (masks p.2.1))| ≤
      (Fintype.card (EncoderCopies R L) : ℝ) * (support F).card * b ^ Fintype.card R := by
  have h := orImage_frequency_error_of_decode hF (encoderReadings F masks) (encoderDecode F)
    _ (encoder_failure_probability_le hF masks b hb) p
  obtain ⟨x, i, r⟩ := p
  simpa only [encoderReading_absence, encoderImage] using h

end Frankl
