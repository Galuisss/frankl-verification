import Frankl.RegularPower
import Frankl.RegularImage

/-! Union-preserving OR readings and their exact marginals under independent inputs. -/

noncomputable section

namespace Frankl

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

/-- An OR reading uses at most one incidence bit from each independent copy. -/
def readingPresent (r : ι → Option α) (x : ι → Finset α) : Prop :=
  ∃ j, match r j with | none => False | some i => i ∈ x j

def readingAbsent (r : ι → Option α) (x : ι → Finset α) : Prop :=
  ∀ j, match r j with | none => True | some i => i ∉ x j

instance readingPresentDecidable (r : ι → Option α) (x : ι → Finset α) :
    Decidable (readingPresent r x) := by
  unfold readingPresent
  haveI : DecidablePred (fun j => match r j with | none => False | some i => i ∈ x j) :=
    fun j => by dsimp only; cases r j <;> infer_instance
  infer_instance

instance readingAbsentDecidable (r : ι → Option α) (x : ι → Finset α) :
    Decidable (readingAbsent r x) := by
  unfold readingAbsent
  haveI : DecidablePred (fun j => match r j with | none => True | some i => i ∉ x j) :=
    fun j => by dsimp only; cases r j <;> infer_instance
  infer_instance

@[simp] theorem not_readingPresent (r : ι → Option α) (x : ι → Finset α) :
    ¬ readingPresent r x ↔ readingAbsent r x := by
  simp only [readingPresent, readingAbsent, not_exists]
  apply forall_congr'
  intro j
  cases r j <;> simp

theorem readingPresent_union (r : ι → Option α) (x y : ι → Finset α) :
    readingPresent r (fun j => x j ∪ y j) ↔ readingPresent r x ∨ readingPresent r y := by
  constructor
  · rintro ⟨j, hj⟩
    cases hr : r j with
    | none => simp [hr] at hj
    | some i =>
      have hi : i ∈ x j ∪ y j := by simpa only [hr] using hj
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Or.inl ⟨j, by simpa only [hr] using hi⟩
      · exact Or.inr ⟨j, by simpa only [hr] using hi⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · refine ⟨j, ?_⟩
      cases hr : r j with
      | none => simp [hr] at hj
      | some i =>
        have hi : i ∈ x j := by simpa only [hr] using hj
        simpa only [hr] using Finset.mem_union_left (y j) hi
    · refine ⟨j, ?_⟩
      cases hr : r j with
      | none => simp [hr] at hj
      | some i =>
        have hi : i ∈ y j := by simpa only [hr] using hj
        simpa only [hr] using Finset.mem_union_right (x j) hi

/-- Absence probability of an OR reading under the independent uniform input law. -/
def readingAbsenceProbability (F : Family α) (r : ι → Option α) : ℝ :=
  ∏ j, match r j with | none => 1 | some i => 1 - frequency F i

theorem productSource_nonempty {F : Family α} (hF : F.Nonempty) :
    (productSource (ι := ι) F).Nonempty := by
  obtain ⟨A, hA⟩ := hF
  exact ⟨fun _ => A, mem_productSource.mpr (fun _ => hA)⟩

/-- The independent absence probability is a product, including unused copies as factors one. -/
theorem uniform_reading_absence {F : Family α} (hF : F.Nonempty) (r : ι → Option α) :
    (((productSource (ι := ι) F).filter (fun x => readingAbsent r x)).card : ℝ) /
      (productSource (ι := ι) F).card = readingAbsenceProbability F r := by
  classical
  let p : ι → Finset α → Prop := fun j A => match r j with | none => True | some i => i ∉ A
  have hprod := uniform_product_conditions F p
  unfold readingAbsenceProbability
  have heq : (productSource (ι := ι) F).filter (fun x => readingAbsent r x) =
      (productSource (ι := ι) F).filter (fun x => ∀ j, p j (x j)) := by
    ext x
    simp only [Finset.mem_filter]
    rfl
  rw [heq, hprod]
  apply Finset.prod_congr rfl
  intro j hj
  cases hr : r j with
  | none =>
    have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
    simp [p, hr, hN]
  | some i =>
    have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
    have hpart := Finset.card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
    have hreal : (count F i : ℝ) + ((F.filter fun A => i ∉ A).card : ℝ) = F.card := by
      exact_mod_cast hpart
    simp only [p, hr]
    rw [show ((F.filter fun A => i ∉ A).card : ℝ) = (F.card : ℝ) - count F i by linarith,
      sub_div, div_self hN]
    rfl

/-- Presence is one minus the product absence probability. -/
theorem uniform_reading_presence {F : Family α} (hF : F.Nonempty) (r : ι → Option α) :
    (((productSource (ι := ι) F).filter (fun x => readingPresent r x)).card : ℝ) /
      (productSource (ι := ι) F).card = 1 - readingAbsenceProbability F r := by
  classical
  have hN : ((productSource (ι := ι) F).card : ℝ) ≠ 0 := by
    exact_mod_cast (productSource_nonempty hF).card_pos.ne'
  have hp := Finset.card_filter_add_card_filter_not (s := productSource (ι := ι) F)
    (fun x => readingPresent r x)
  have hsum : (((productSource (ι := ι) F).filter fun x => readingPresent r x).card : ℝ) +
      (((productSource (ι := ι) F).filter fun x => readingAbsent r x).card : ℝ) = (productSource (ι := ι) F).card := by
    simpa only [not_readingPresent] using (show
      (((productSource (ι := ι) F).filter fun x => readingPresent r x).card : ℝ) +
      (((productSource (ι := ι) F).filter fun x => ¬ readingPresent r x).card : ℝ) = (productSource (ι := ι) F).card by
        exact_mod_cast hp)
  rw [← uniform_reading_absence hF]
  have h := congrArg (fun z : ℝ => z / (productSource (ι := ι) F).card) hsum
  rw [add_div, div_self hN] at h
  linarith

variable [DecidableEq κ] [Fintype κ]

/-- Output one OR incidence bit for each reading. -/
def orRow (readings : κ → ι → Option α) (x : ι → Finset α) : Finset κ := by
  classical
  exact Finset.univ.filter fun b => readingPresent (readings b) x

@[simp] theorem mem_orRow (readings : κ → ι → Option α) (x : ι → Finset α) (b : κ) :
    b ∈ orRow readings x ↔ readingPresent (readings b) x := by
  classical
  simp [orRow]

theorem orRow_union (readings : κ → ι → Option α) (x y : ι → Finset α) :
    orRow readings (fun j => x j ∪ y j) = orRow readings x ∪ orRow readings y := by
  ext b
  simp only [mem_orRow, Finset.mem_union, readingPresent_union]

/-- Uniform image of the OR encoding. -/
def orImage (F : Family α) (readings : κ → ι → Option α) : Family κ :=
  (productSource (ι := ι) F).image (orRow readings)

theorem UnionClosed.orImage {F : Family α} (hF : UnionClosed F) (readings : κ → ι → Option α) :
    UnionClosed (Frankl.orImage F readings) := by
  intro A hA B hB
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
  exact Finset.mem_image.mpr ⟨fun j => x j ∪ y j,
    mem_productSource.mpr (fun j => hF (mem_productSource.mp hx j) (mem_productSource.mp hy j)),
    orRow_union readings x y⟩

/-- A decoding-failure bound controls each ordinary frequency in the uniform image. -/
theorem orImage_frequency_error_of_decode {F : Family α} (hF : F.Nonempty)
    (readings : κ → ι → Option α) (decode : Finset κ → (ι → Finset α)) (ε : ℝ)
    (hε : (((productSource (ι := ι) F).filter (fun x => decode (orRow readings x) ≠ x)).card : ℝ) /
      (productSource (ι := ι) F).card ≤ ε) (b : κ) :
    |frequency (orImage F readings) b - (1 - readingAbsenceProbability F (readings b))| ≤ ε := by
  classical
  have h := uniform_image_error_of_decode (productSource (ι := ι) F) (productSource_nonempty hF)
    (orRow readings) decode (fun A => b ∈ A) ε hε
  have heq : (productSource (ι := ι) F).filter (fun x => b ∈ orRow readings x) =
      (productSource (ι := ι) F).filter (fun x => readingPresent (readings b) x) := by
    ext x
    simp
  rw [heq, uniform_reading_presence hF] at h
  simpa only [frequency, count, orImage, abs_sub_comm] using h

end Frankl
