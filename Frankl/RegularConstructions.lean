import Frankl.Family

/-! Products and the rare top-row marker construction. -/

noncomputable section

namespace Frankl

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Relabel every element by an injective map. -/
def mapFamily (f : α → β) (F : Family α) : Family β := F.image (Finset.image f)

@[simp] theorem mapFamily_card {f : α → β} (hf : Function.Injective f) (F : Family α) :
    (Frankl.mapFamily f F).card = F.card :=
  Finset.card_image_of_injective _ (Finset.image_injective hf)

theorem UnionClosed.mapFamily {F : Family α} (hF : UnionClosed F) (f : α → β) :
    UnionClosed (Frankl.mapFamily f F) := by
  intro A hA B hB
  obtain ⟨A, hA', rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B, hB', rfl⟩ := Finset.mem_image.mp hB
  exact Finset.mem_image.mpr ⟨A ∪ B, hF hA' hB', Finset.image_union _ _⟩

theorem count_mapFamily {f : α → β} (hf : Function.Injective f) (F : Family α) (i : α) :
    count (Frankl.mapFamily f F) (f i) = count F i := by
  unfold count mapFamily
  rw [Finset.filter_image]
  simp only [Finset.mem_image, hf.eq_iff, exists_eq_right]
  exact Finset.card_image_of_injective _ (Finset.image_injective hf)

@[simp] theorem frequency_mapFamily {f : α → β} (hf : Function.Injective f)
    (F : Family α) (i : α) : frequency (Frankl.mapFamily f F) (f i) = frequency F i := by
  simp [frequency, mapFamily_card hf, count_mapFamily hf]

@[simp] theorem support_mapFamily (f : α → β) (F : Family α) :
    support (Frankl.mapFamily f F) = (support F).image f := by
  ext b
  constructor
  · intro hb
    obtain ⟨B, hB, hb⟩ := mem_support.mp hb
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨a, mem_support.mpr ⟨A, hA, ha⟩, rfl⟩
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨A, hA, ha⟩ := mem_support.mp ha
    exact mem_support.mpr ⟨A.image f, Finset.mem_image.mpr ⟨A, hA, rfl⟩,
      Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

theorem HasNonempty.mapFamily {F : Family α} (hF : HasNonempty F) (f : α → β) :
    HasNonempty (Frankl.mapFamily f F) := by
  rw [hasNonempty_iff, support_mapFamily]
  exact Finset.image_nonempty.mpr (hasNonempty_iff.mp hF)

theorem HasFrequency.mapFamily {F : Family α} {b : ℝ} (hF : HasFrequency F b)
    {f : α → β} (hf : Function.Injective f) : HasFrequency (Frankl.mapFamily f F) b := by
  intro j hj
  rw [support_mapFamily] at hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  simpa only [frequency_mapFamily hf] using hF i hi

theorem Regular.mapFamily {F : Family α} (hF : Regular F)
    {f : α → β} (hf : Function.Injective f) : Regular (Frankl.mapFamily f F) := by
  intro i hi j hj
  rw [support_mapFamily] at hi hj
  obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp hj
  simpa only [count_mapFamily hf] using hF hi' hj'

theorem Separating.mapFamily {F : Family α} (hF : Separating F)
    {f : α → β} (hf : Function.Injective f) : Separating (Frankl.mapFamily f F) := by
  intro i hi j hj h
  rw [support_mapFamily] at hi hj
  obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp hj
  apply congrArg f
  apply hF hi' hj'
  intro A hA
  have hA' : A.image f ∈ Frankl.mapFamily f F := Finset.mem_image.mpr ⟨A, hA, rfl⟩
  simpa only [Finset.mem_image, hf.eq_iff, exists_eq_right] using h _ hA'

@[simp] theorem maxCount_mapFamily {f : α → β} (hf : Function.Injective f) (F : Family α) :
    maxCount (Frankl.mapFamily f F) = maxCount F := by
  unfold maxCount
  rw [support_mapFamily, Finset.sup_image]
  congr 1
  funext i
  exact count_mapFamily hf F i

@[simp] theorem maxFrequency_mapFamily {f : α → β} (hf : Function.Injective f) (F : Family α) :
    maxFrequency (Frankl.mapFamily f F) = maxFrequency F := by
  simp only [maxFrequency, maxCount_mapFamily hf, mapFamily_card hf]

theorem UnionClosed.of_mapFamily {F : Family α} {f : α → β}
    (hf : Function.Injective f) (hF : UnionClosed (Frankl.mapFamily f F)) : UnionClosed F := by
  intro A hA B hB
  have hA' : A.image f ∈ Frankl.mapFamily f F := Finset.mem_image.mpr ⟨A, hA, rfl⟩
  have hB' : B.image f ∈ Frankl.mapFamily f F := Finset.mem_image.mpr ⟨B, hB, rfl⟩
  obtain ⟨C, hC, heq⟩ := Finset.mem_image.mp (hF hA' hB')
  have hrow : C = A ∪ B := Finset.image_injective hf (heq.trans (Finset.image_union A B).symm)
  exact hrow ▸ hC

theorem HasNonempty.of_mapFamily {F : Family α} {f : α → β}
    (hF : HasNonempty (Frankl.mapFamily f F)) : HasNonempty F := by
  rw [hasNonempty_iff, support_mapFamily] at hF
  exact hasNonempty_iff.mpr (Finset.image_nonempty.mp hF)

theorem Regular.of_mapFamily {F : Family α} {f : α → β}
    (hf : Function.Injective f) (hF : Regular (Frankl.mapFamily f F)) : Regular F := by
  intro i hi j hj
  have hi' : f i ∈ support (Frankl.mapFamily f F) := by
    rw [support_mapFamily]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hj' : f j ∈ support (Frankl.mapFamily f F) := by
    rw [support_mapFamily]
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  simpa only [count_mapFamily hf] using hF hi' hj'

theorem HasFrequency.of_mapFamily {F : Family α} {f : α → β} {b : ℝ}
    (hf : Function.Injective f) (hF : HasFrequency (Frankl.mapFamily f F) b) : HasFrequency F b := by
  intro i hi
  have hi' : f i ∈ support (Frankl.mapFamily f F) := by
    rw [support_mapFamily]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simpa only [frequency_mapFamily hf] using hF (f i) hi'

theorem Separating.of_mapFamily {F : Family α} {f : α → β}
    (hf : Function.Injective f) (hF : Separating (Frankl.mapFamily f F)) : Separating F := by
  intro i hi j hj h
  have hi' : f i ∈ support (Frankl.mapFamily f F) := by
    rw [support_mapFamily]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hj' : f j ∈ support (Frankl.mapFamily f F) := by
    rw [support_mapFamily]
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  apply hf
  apply hF hi' hj'
  intro B hB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
  simpa only [Finset.mem_image, hf.eq_iff, exists_eq_right] using h A hA

/-- Disjoint-ground-set product of two finite families. -/
def productFamily (F : Family α) (G : Family β) : Family (α ⊕ β) :=
  (F.product G).image fun AB => AB.1.disjSum AB.2

private theorem pairRow_injective : Function.Injective
    (fun AB : Finset α × Finset β => AB.1.disjSum AB.2) := by
  intro AB CD h
  exact Prod.ext (Finset.disjSum_inj.mp h).1 (Finset.disjSum_inj.mp h).2

@[simp] theorem productFamily_card (F : Family α) (G : Family β) :
    (productFamily F G).card = F.card * G.card := by
  simp only [productFamily, Finset.card_image_of_injective _ pairRow_injective,
    Finset.product_eq_sprod, Finset.card_product]

theorem disjSum_union (A A' : Finset α) (B B' : Finset β) :
    (A ∪ A').disjSum (B ∪ B') = A.disjSum B ∪ A'.disjSum B' := by
  ext i
  cases i <;> simp

theorem UnionClosed.product {F : Family α} {G : Family β}
    (hF : UnionClosed F) (hG : UnionClosed G) : UnionClosed (productFamily F G) := by
  intro A hA B hB
  obtain ⟨⟨A, C⟩, hAC, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨⟨B, D⟩, hBD, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨hA', hC⟩ := Finset.mem_product.mp hAC
  obtain ⟨hB', hD⟩ := Finset.mem_product.mp hBD
  exact Finset.mem_image.mpr ⟨(A ∪ B, C ∪ D),
    Finset.mem_product.mpr ⟨hF hA' hB', hG hC hD⟩, disjSum_union A B C D⟩

@[simp] theorem count_productFamily_inl (F : Family α) (G : Family β) (i : α) :
    count (productFamily F G) (.inl i) = count F i * G.card := by
  unfold count productFamily
  rw [Finset.filter_image]
  simp only [Finset.inl_mem_disjSum]
  have heq : (F.product G).filter (fun AB => i ∈ AB.1) = (F.filter fun A => i ∈ A).product G := by
    ext AB
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    tauto
  rw [heq, Finset.card_image_of_injective _ pairRow_injective]
  simp only [Finset.product_eq_sprod, Finset.card_product]

@[simp] theorem count_productFamily_inr (F : Family α) (G : Family β) (i : β) :
    count (productFamily F G) (.inr i) = F.card * count G i := by
  unfold count productFamily
  rw [Finset.filter_image]
  simp only [Finset.inr_mem_disjSum]
  have heq : (F.product G).filter (fun AB => i ∈ AB.2) = F.product (G.filter fun A => i ∈ A) := by
    ext AB
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    tauto
  rw [heq, Finset.card_image_of_injective _ pairRow_injective]
  simp only [Finset.product_eq_sprod, Finset.card_product]

@[simp] theorem frequency_productFamily_inl (F : Family α) {G : Family β}
    (hG : G.Nonempty) (i : α) : frequency (productFamily F G) (.inl i) = frequency F i := by
  have hcard : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  simp only [frequency, count_productFamily_inl, productFamily_card, Nat.cast_mul]
  exact mul_div_mul_right _ _ hcard

@[simp] theorem frequency_productFamily_inr {F : Family α} (hF : F.Nonempty)
    (G : Family β) (i : β) : frequency (productFamily F G) (.inr i) = frequency G i := by
  have hcard : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  simp only [frequency, count_productFamily_inr, productFamily_card, Nat.cast_mul]
  exact mul_div_mul_left _ _ hcard

/-- Add a single top row carrying a fresh marker. -/
def markedTop (F : Family α) : Finset (Option α) := insert none ((support F).image some)

def markerFamily (F : Family α) : Family (Option α) := insert (markedTop F) (mapFamily some F)

@[simp] theorem none_not_mem_some_image (A : Finset α) : (none : Option α) ∉ A.image some := by
  simp

@[simp] theorem markedTop_not_mem_map (F : Family α) : markedTop F ∉ mapFamily some F := by
  intro h
  obtain ⟨A, hA, heq⟩ := Finset.mem_image.mp h
  have hn : (none : Option α) ∈ markedTop F := Finset.mem_insert_self _ _
  rw [← heq] at hn
  exact none_not_mem_some_image A hn

@[simp] theorem markerFamily_card (F : Family α) : (markerFamily F).card = F.card + 1 := by
  simp [markerFamily, mapFamily_card (Option.some_injective α)]

theorem UnionClosed.markerFamily {F : Family α} (hF : UnionClosed F) :
    UnionClosed (Frankl.markerFamily F) := by
  have hsub : ∀ A ∈ Frankl.mapFamily some F, A ⊆ markedTop F := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, mem_support.mpr ⟨B, hB, hj⟩, rfl⟩)
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA
  · rcases Finset.mem_insert.mp hB with rfl | hB
    · simpa only [Finset.union_self] using hA
    · rw [Finset.union_eq_left.mpr (hsub B hB)]
      exact Finset.mem_insert_self _ _
  · rcases Finset.mem_insert.mp hB with rfl | hB
    · rw [Finset.union_eq_right.mpr (hsub A hA)]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((hF.mapFamily some) hA hB)

@[simp] theorem markerFamily_count_none (F : Family α) : count (markerFamily F) none = 1 := by
  have hempty : (mapFamily some F).filter (fun A => (none : Option α) ∈ A) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro A hA
    obtain ⟨hA, hn⟩ := Finset.mem_filter.mp hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact none_not_mem_some_image B hn

  simp [count, markerFamily, Finset.filter_insert, markedTop, hempty]

theorem markerFamily_count_some {F : Family α} {i : α} (hi : i ∈ support F) :
    count (markerFamily F) (some i) = count F i + 1 := by
  have hitop : some i ∈ markedTop F := by
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  unfold count
  rw [markerFamily, Finset.filter_insert, if_pos hitop]
  rw [Finset.card_insert_of_notMem]
  · rw [← count, count_mapFamily (Option.some_injective α)]
    rfl
  · intro h
    exact markedTop_not_mem_map F (Finset.mem_filter.mp h).1

@[simp] theorem markerFamily_frequency_none (F : Family α) :
    frequency (markerFamily F) none = 1 / ((F.card : ℝ) + 1) := by
  simp [frequency]

/-- Every old marginal is raised toward one by exactly the marker frequency. -/
theorem markerFamily_frequency_some {F : Family α} {i : α} (hi : i ∈ support F) :
    frequency (markerFamily F) (some i) =
      frequency F i + (1 - frequency F i) / ((F.card : ℝ) + 1) := by
  have hN : (F.card : ℝ) ≠ 0 := by
    have hp := count_pos_iff.mpr hi
    have hcard := lt_of_lt_of_le hp (count_le_card F i)
    exact_mod_cast hcard.ne'
  have hN1 : (F.card : ℝ) + 1 ≠ 0 := by positivity
  simp only [frequency, markerFamily_count_some hi, markerFamily_card, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

end Frankl
