import Frankl.RegularMarkers

/-! A polynomial-sized collection of exponentially fine rare markers. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

def rareMarkerFactor (F : Family α) (j : ℕ) : Family (Option (ℕ × α)) :=
  markerFamily (copiesOnNat F j)

def rareMarkerBase (F : Family α) (j₀ k : ℕ) : Family (Fin (k + 1) × Option (ℕ × α)) :=
  familyProduct fun r : Fin (k + 1) => rareMarkerFactor F (j₀ + r.val)

@[simp] theorem rareMarkerFactor_card (F : Family α) (j : ℕ) :
    (rareMarkerFactor F j).card = F.card ^ j + 1 := by
  simp [rareMarkerFactor]

theorem rareMarkerFactor_nonempty (F : Family α) (j : ℕ) : (rareMarkerFactor F j).Nonempty :=
  (markerFamily_hasNonempty _).nonempty

theorem rareMarkerBase_unionClosed {F : Family α} (hu : UnionClosed F) (j₀ k : ℕ) :
    UnionClosed (rareMarkerBase F j₀ k) :=
  UnionClosed.familyProduct (fun r => (copiesOnNat_unionClosed hu _).markerFamily)

theorem rareMarkerBase_hasNonempty (F : Family α) (j₀ k : ℕ) :
    HasNonempty (rareMarkerBase F j₀ k) := by
  rw [hasNonempty_iff]
  refine ⟨(0, none), ?_⟩
  rw [rareMarkerBase, support_familyProduct (fun r => rareMarkerFactor_nonempty F _)]
  apply Finset.mem_biUnion.mpr
  refine ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ⟨none, ?_, rfl⟩⟩
  rw [rareMarkerFactor, support_markerFamily]
  exact Finset.mem_insert_self _ _

@[simp] theorem rareMarkerBase_card (F : Family α) (j₀ k : ℕ) :
    (rareMarkerBase F j₀ k).card = ∏ r : Fin (k + 1), (F.card ^ (j₀ + r.val) + 1) := by
  simp [rareMarkerBase]

theorem rareMarkerBase_support_card {F : Family α} (hn : F.Nonempty) (j₀ k : ℕ) :
    (support (rareMarkerBase F j₀ k)).card =
      ∑ r : Fin (k + 1), ((j₀ + r.val) * (support F).card + 1) := by
  rw [rareMarkerBase, support_familyProduct_card (fun r => rareMarkerFactor_nonempty F _)]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [rareMarkerFactor, support_markerFamily_card, copiesOnNat_support_card hn]

/-- The number of active columns is quadratic in the number of marker scales. -/
theorem rareMarkerBase_support_card_le {F : Family α} (hn : F.Nonempty) (j₀ k : ℕ) :
    (support (rareMarkerBase F j₀ k)).card ≤
      (k + 1) * ((j₀ + k) * (support F).card + 1) := by
  rw [rareMarkerBase_support_card hn]
  calc
    _ ≤ ∑ _r : Fin (k + 1), ((j₀ + k) * (support F).card + 1) := by
      apply Finset.sum_le_sum
      intro r hr
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_right
      exact Nat.add_le_add_left (by omega : r.val ≤ k) _
    _ = _ := by simp

theorem rareMarkerFactor_frequency_upper {F : Family α} (hn : F.Nonempty) (j : ℕ) :
    ∀ o ∈ support (rareMarkerFactor F j), frequency (rareMarkerFactor F j) o ≤
      maxFrequency F + (1 - maxFrequency F) / ((F.card : ℝ) ^ j + 1) := by
  intro o ho
  have h := markerFamily_frequency_upper (maxFrequency_nonneg F) (maxFrequency_le_one F)
    (copiesOnNat_frequency_upper hn j) o ho
  simpa only [rareMarkerFactor, copiesOnNat_card, Nat.cast_pow] using h

/-- Every column of the base lies below the frequency of the coarsest marked maximum. -/
theorem rareMarkerBase_frequency_upper {F : Family α} (hn : F.Nonempty) (j₀ k : ℕ) :
    ∀ p ∈ support (rareMarkerBase F j₀ k), frequency (rareMarkerBase F j₀ k) p ≤
      maxFrequency F + (1 - maxFrequency F) / ((F.card : ℝ) ^ j₀ + 1) := by
  rintro ⟨r, o⟩ hp
  have ho : o ∈ support (rareMarkerFactor F (j₀ + r.val)) := by
    rw [rareMarkerBase, support_familyProduct (fun s => rareMarkerFactor_nonempty F _)] at hp
    obtain ⟨s, hs, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨o', ho', heq⟩ := Finset.mem_image.mp hp
    have hsr : s = r := congrArg Prod.fst heq
    have hoo : o' = o := congrArg Prod.snd heq
    simpa only [hsr, hoo] using ho'
  rw [rareMarkerBase, frequency_familyProduct (fun s => rareMarkerFactor_nonempty F _)]
  apply (rareMarkerFactor_frequency_upper hn _ o ho).trans
  have hN : (1 : ℝ) ≤ F.card := by exact_mod_cast hn.card_pos
  have hpow : (F.card : ℝ) ^ j₀ ≤ (F.card : ℝ) ^ (j₀ + r.val) :=
    pow_le_pow_right₀ hN (Nat.le_add_right _ _)
  exact add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr (maxFrequency_le_one F))
    (by positivity) (by linarith)) _

/-- The logarithm of each factor's row count is linear in its product exponent. -/
theorem log_rareMarkerFactor_card_le {F : Family α} (hn : F.Nonempty) (j : ℕ) :
    Real.log ((rareMarkerFactor F j).card : ℝ) ≤ j * Real.log F.card + Real.log 2 := by
  have hN : (1 : ℝ) ≤ F.card := by exact_mod_cast hn.card_pos
  have hNp : (0 : ℝ) < F.card := lt_of_lt_of_le zero_lt_one hN
  have hpow : (1 : ℝ) ≤ (F.card : ℝ) ^ j := one_le_pow₀ hN
  have hle : (F.card : ℝ) ^ j + 1 ≤ 2 * (F.card : ℝ) ^ j := by linarith
  simp only [rareMarkerFactor_card, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  calc
    _ ≤ Real.log (2 * (F.card : ℝ) ^ j) := Real.log_le_log (by positivity) hle
    _ = _ := by rw [Real.log_mul (by norm_num) (pow_ne_zero _ hNp.ne'), Real.log_pow]; ring

/-- The logarithm of the base row count is quadratic in the number of scales. -/
theorem log_rareMarkerBase_card_le {F : Family α} (hn : F.Nonempty) (j₀ k : ℕ) :
    Real.log ((rareMarkerBase F j₀ k).card : ℝ) ≤
      (k + 1 : ℝ) * ((j₀ + k : ℕ) * Real.log F.card + Real.log 2) := by
  have hN : (1 : ℝ) ≤ F.card := by exact_mod_cast hn.card_pos
  have hlog : 0 ≤ Real.log F.card := Real.log_nonneg hN
  rw [rareMarkerBase, familyProduct_card, Nat.cast_prod, Real.log_prod]
  · calc
      _ ≤ ∑ _r : Fin (k + 1), ((j₀ + k : ℕ) * Real.log F.card + Real.log 2) := by
        apply Finset.sum_le_sum
        intro r hr
        apply (log_rareMarkerFactor_card_le hn _).trans
        have hle : ((j₀ + r.val : ℕ) : ℝ) ≤ (j₀ + k : ℕ) := by exact_mod_cast (by omega : j₀ + r.val ≤ j₀ + k)
        exact add_le_add_left (mul_le_mul_of_nonneg_right hle hlog) _
      _ = _ := by simp; ring
  · intro r hr
    have hcard := (rareMarkerFactor_nonempty F (j₀ + r.val)).card_pos
    exact_mod_cast hcard.ne'

end Frankl
