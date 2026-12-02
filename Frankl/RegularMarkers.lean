import Frankl.RegularProduct
import Frankl.RegularWeights

/-! Quantitative frequencies and ground-set sizes of rare marker families. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

@[simp] theorem support_markerFamily (F : Family α) : support (markerFamily F) = markedTop F := by
  ext o
  cases o <;> simp [support, markerFamily, markedTop, mapFamily]

theorem markerFamily_hasNonempty (F : Family α) : HasNonempty (markerFamily F) := by
  rw [hasNonempty_iff, support_markerFamily]
  exact ⟨none, Finset.mem_insert_self _ _⟩

@[simp] theorem support_markerFamily_card (F : Family α) :
    (support (markerFamily F)).card = (support F).card + 1 := by
  rw [support_markerFamily]
  simp [markedTop, Finset.card_image_of_injective _ (Option.some_injective α)]

/-- Marker addition raises a marginal bound P to P+(1−P)/(N+1). -/
theorem markerFamily_frequency_upper {F : Family α} {P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hF : ∀ i ∈ support F, frequency F i ≤ P) :
    ∀ o ∈ support (markerFamily F), frequency (markerFamily F) o ≤ P + (1 - P) / ((F.card : ℝ) + 1) := by
  let q : ℝ := 1 / ((F.card : ℝ) + 1)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    have hN : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    linarith
  intro o ho
  cases o with
  | none =>
    rw [markerFamily_frequency_none]
    simp only [div_eq_mul_inv, one_mul]
    have h := mul_nonneg hP0 (sub_nonneg.mpr hq1)
    simp only [q, one_div] at h
    nlinarith only [h]
  | some i =>
    have hi : i ∈ support F := by
      rw [support_markerFamily] at ho
      simpa only [markedTop, Finset.mem_insert, Option.some_ne_none, false_or,
        Finset.mem_image, Option.some.injEq, exists_eq_right] using ho
    rw [markerFamily_frequency_some hi]
    simp only [div_eq_mul_inv, one_mul]
    have h := mul_nonneg (sub_nonneg.mpr (hF i hi)) (sub_nonneg.mpr hq1)
    simp only [q, one_div] at h
    nlinarith only [h]

/-- The displayed upper marginal is attained at a maximum-frequency old column. -/
theorem maxFrequency_markerFamily {F : Family α} (hn : HasNonempty F) :
    maxFrequency (markerFamily F) =
      maxFrequency F + (1 - maxFrequency F) / ((F.card : ℝ) + 1) := by
  apply le_antisymm
  · obtain ⟨o, ho, heq⟩ := exists_frequency_eq_max (markerFamily_hasNonempty F)
    rw [← heq]
    exact markerFamily_frequency_upper (maxFrequency_nonneg F) (maxFrequency_le_one F)
      (fun i hi => frequency_le_maxFrequency hi) o ho
  · obtain ⟨i, hi, heq⟩ := exists_frequency_eq_max hn
    have his : some i ∈ support (markerFamily F) := by
      rw [support_markerFamily]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have h := frequency_le_maxFrequency his
    rwa [markerFamily_frequency_some hi, heq] at h

/-- Embed j independent copies on a common countable index type. -/
def copiesOnNat (F : Family α) (j : ℕ) : Family (ℕ × α) :=
  mapFamily (fun p : Fin j × α => (p.1.val, p.2)) (powerFamily (ι := Fin j) F)

private theorem finPair_nat_injective (j : ℕ) : Function.Injective
    (fun p : Fin j × α => (p.1.val, p.2)) := by
  intro p q h
  exact Prod.ext (Fin.ext (congrArg (fun r : ℕ × α => r.1) h))
    (congrArg (fun r : ℕ × α => r.2) h)

@[simp] theorem copiesOnNat_card (F : Family α) (j : ℕ) : (copiesOnNat F j).card = F.card ^ j := by
  simp [copiesOnNat, mapFamily_card (finPair_nat_injective j)]

theorem copiesOnNat_unionClosed {F : Family α} (hu : UnionClosed F) (j : ℕ) :
    UnionClosed (copiesOnNat F j) := hu.powerFamily.mapFamily _

theorem copiesOnNat_nonempty {F : Family α} (hn : F.Nonempty) (j : ℕ) :
    (copiesOnNat F j).Nonempty := by
  apply Finset.image_nonempty.mpr
  exact familyProduct_nonempty (fun _ : Fin j => hn)

@[simp] theorem copiesOnNat_support_card {F : Family α} (hn : F.Nonempty) (j : ℕ) :
    (support (copiesOnNat F j)).card = j * (support F).card := by
  rw [copiesOnNat, support_mapFamily, Finset.card_image_of_injective _ (finPair_nat_injective j),
    support_powerFamily hn, Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem copiesOnNat_frequency_upper {F : Family α} (hn : F.Nonempty) (j : ℕ) :
    ∀ p ∈ support (copiesOnNat F j), frequency (copiesOnNat F j) p ≤ maxFrequency F := by
  intro p hp
  rw [copiesOnNat, support_mapFamily] at hp
  obtain ⟨⟨r, i⟩, hri, rfl⟩ := Finset.mem_image.mp hp
  rw [support_powerFamily hn] at hri
  have hi := (Finset.mem_product.mp hri).2
  rw [copiesOnNat, frequency_mapFamily (finPair_nat_injective j), frequency_powerFamily hn]
  exact frequency_le_maxFrequency hi

end Frankl
