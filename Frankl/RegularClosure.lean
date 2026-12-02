import Frankl.RegularFiniteModel
import Frankl.RegularSeparation

/-! The universal infimum and the set of separating regular common frequencies. -/

noncomputable section

namespace Frankl

/-- All maximum frequencies, using finite ordinal ground sets to fix the universe. -/
def frequencyValues : Set ℝ :=
  {p | ∃ n : ℕ, ∃ F : Family (Fin n), UnionClosed F ∧ HasNonempty F ∧ maxFrequency F = p}

/-- The optimal universal frequency bound. -/
def cUC : ℝ := sInf frequencyValues

/-- Common frequencies of finite separating regular union-closed families. -/
def regularFrequencyValues : Set ℝ :=
  {p | ∃ n : ℕ, ∃ F : Family (Fin n), UnionClosed F ∧ HasNonempty F ∧
    Regular F ∧ Separating F ∧ HasFrequency F p}

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Reindex a finite ground set by its finite ordinal. -/
def reindex (F : Family α) : Family (Fin (Fintype.card α)) := mapFamily (Fintype.equivFin α) F

@[simp] theorem reindex_card (F : Family α) : (reindex F).card = F.card :=
  mapFamily_card (Fintype.equivFin α).injective F

@[simp] theorem frequency_reindex (F : Family α) (i : α) :
    frequency (reindex F) (Fintype.equivFin α i) = frequency F i :=
  frequency_mapFamily (Fintype.equivFin α).injective F i

@[simp] theorem maxFrequency_reindex (F : Family α) : maxFrequency (reindex F) = maxFrequency F :=
  maxFrequency_mapFamily (Fintype.equivFin α).injective F

theorem UnionClosed.reindex {F : Family α} (hF : UnionClosed F) :
    UnionClosed (Frankl.reindex F) := hF.mapFamily _

theorem HasNonempty.reindex {F : Family α} (hF : HasNonempty F) :
    HasNonempty (Frankl.reindex F) := hF.mapFamily _

theorem Regular.reindex {F : Family α} (hF : Regular F) :
    Regular (Frankl.reindex F) := hF.mapFamily (Fintype.equivFin α).injective

theorem Separating.reindex {F : Family α} (hF : Separating F) :
    Separating (Frankl.reindex F) := hF.mapFamily (Fintype.equivFin α).injective

theorem HasFrequency.reindex {F : Family α} {b : ℝ} (hF : HasFrequency F b) :
    HasFrequency (Frankl.reindex F) b := hF.mapFamily (Fintype.equivFin α).injective

omit [Fintype α] in
/-- The finite-ordinal definition includes arbitrary finite families. -/
theorem maxFrequency_mem_frequencyValues {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F) :
    maxFrequency F ∈ frequencyValues :=
  ⟨Fintype.card (support F), finiteModel F, hu.finiteModel, hn.finiteModel, maxFrequency_finiteModel F⟩

omit [Fintype α] in
theorem commonFrequency_mem_regularFrequencyValues {F : Family α} {b : ℝ}
    (hu : UnionClosed F) (hn : HasNonempty F) (hr : Regular F)
    (hs : Separating F) (hb : HasFrequency F b) : b ∈ regularFrequencyValues :=
  ⟨Fintype.card (support F), finiteModel F, hu.finiteModel, hn.finiteModel, hr.finiteModel,
    hs.finiteModel, hb.finiteModel⟩

theorem frequencyValues_bddBelow : BddBelow frequencyValues := by
  refine ⟨0, ?_⟩
  rintro p ⟨n, F, hu, hn, rfl⟩
  exact maxFrequency_nonneg F

theorem regularFrequencyValues_subset_frequencyValues : regularFrequencyValues ⊆ frequencyValues := by
  rintro p ⟨n, F, hu, hn, hr, hs, hp⟩
  exact ⟨n, F, hu, hn, hp.maxFrequency_eq hn⟩

omit [Fintype α] in
theorem cUC_le_maxFrequency {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F) :
    cUC ≤ maxFrequency F :=
  csInf_le frequencyValues_bddBelow (maxFrequency_mem_frequencyValues hu hn)

private def oneFamily : Family (Fin 1) := {Finset.univ}

private theorem oneFamily_nonempty : HasNonempty oneFamily := by
  exact ⟨Finset.univ, Finset.mem_singleton_self _, ⟨0, Finset.mem_univ _⟩⟩

private theorem oneFamily_unionClosed : UnionClosed oneFamily := by
  intro A hA B hB
  have hA : A = Finset.univ := Finset.mem_singleton.mp hA
  have hB : B = Finset.univ := Finset.mem_singleton.mp hB
  simp [oneFamily, hA, hB]

private theorem oneFamily_frequency : HasFrequency oneFamily 1 := by
  intro i hi
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst i
  simp [frequency, count, oneFamily, Finset.filter_singleton]

theorem one_mem_regularFrequencyValues : (1 : ℝ) ∈ regularFrequencyValues := by
  refine ⟨1, oneFamily, oneFamily_unionClosed, oneFamily_nonempty, oneFamily_frequency.regular, ?_,
    oneFamily_frequency⟩
  intro i hi j hj h
  exact Subsingleton.elim i j

theorem frequencyValues_nonempty : frequencyValues.Nonempty :=
  ⟨1, regularFrequencyValues_subset_frequencyValues one_mem_regularFrequencyValues⟩

theorem regularFrequencyValues_nonempty : regularFrequencyValues.Nonempty :=
  ⟨1, one_mem_regularFrequencyValues⟩

theorem cUC_nonneg : 0 ≤ cUC := by
  apply le_csInf frequencyValues_nonempty
  rintro p ⟨n, F, hu, hn, rfl⟩
  exact maxFrequency_nonneg F

/-- Every point in the closure of the regular frequency set satisfies the universal bound. -/
theorem closure_regularFrequencyValues_subset : closure regularFrequencyValues ⊆ Set.Icc cUC 1 := by
  apply closure_minimal _ isClosed_Icc
  rintro p ⟨n, F, hu, hn, hr, hs, hp⟩
  have heq := hp.maxFrequency_eq hn
  rw [← heq]
  exact ⟨cUC_le_maxFrequency hu hn, maxFrequency_le_one F⟩

private def halfFamily : Family (Fin 1) := {∅, Finset.univ}

private theorem halfFamily_nonempty : HasNonempty halfFamily := by
  exact ⟨Finset.univ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    ⟨0, Finset.mem_univ _⟩⟩

private theorem halfFamily_unionClosed : UnionClosed halfFamily := by
  intro A hA B hB
  have hA : A = ∅ ∨ A = Finset.univ := by simpa [halfFamily] using hA
  have hB : B = ∅ ∨ B = Finset.univ := by simpa [halfFamily] using hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp [halfFamily]

private theorem halfFamily_frequency : HasFrequency halfFamily (1 / 2) := by
  intro i hi
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst i
  simp [frequency, count, halfFamily, Finset.filter_insert, Finset.filter_singleton]

theorem half_mem_regularFrequencyValues : (1 / 2 : ℝ) ∈ regularFrequencyValues := by
  refine ⟨1, halfFamily, halfFamily_unionClosed, halfFamily_nonempty, halfFamily_frequency.regular,
    ?_, halfFamily_frequency⟩
  intro i hi j hj h
  exact Subsingleton.elim i j

theorem cUC_le_half : cUC ≤ 1 / 2 :=
  csInf_le frequencyValues_bddBelow (regularFrequencyValues_subset_frequencyValues half_mem_regularFrequencyValues)

/-- A bound valid for every finite family is a bound on the optimal infimum. -/
theorem le_cUC_of_forall {c : ℝ}
    (hc : ∀ n : ℕ, ∀ F : Family (Fin n), UnionClosed F → HasNonempty F → c ≤ maxFrequency F) :
    c ≤ cUC := by
  apply le_csInf frequencyValues_nonempty
  rintro p ⟨n, F, hu, hn, rfl⟩
  exact hc n F hu hn

/-- Every number strictly above the optimal infimum admits a family with a smaller maximum frequency. -/
theorem exists_maxFrequency_lt {b : ℝ} (hb : cUC < b) :
    ∃ n : ℕ, ∃ F : Family (Fin n), UnionClosed F ∧ HasNonempty F ∧ maxFrequency F < b := by
  obtain ⟨p, ⟨n, F, hu, hn, heq⟩, hp⟩ := exists_lt_of_csInf_lt frequencyValues_nonempty hb
  exact ⟨n, F, hu, hn, heq ▸ hp⟩

theorem cUC_mem_closure_frequencyValues : cUC ∈ closure frequencyValues :=
  csInf_mem_closure frequencyValues_nonempty frequencyValues_bddBelow

end Frankl
