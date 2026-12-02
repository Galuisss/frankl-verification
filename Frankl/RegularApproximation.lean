import Frankl.RegularExact
import Frankl.RegularClosure

/-! Quantitative frequency error for exact regularization. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Exact regularization changes the minimum old frequency by at most the relative number
    of added rows. The resulting frequency belongs to the separating regular spectrum. -/
theorem exists_regular_frequency_between {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (a h : ℕ) (ha : ∀ i ∈ support F, a ≤ count F i)
    (hh : 2 ≤ h) (hpow : F.card ≤ 2 ^ (h - 1)) :
    ∃ q ∈ regularFrequencyValues,
      (a : ℝ) / F.card ≤ q ∧
      q ≤ (a : ℝ) / F.card +
        (2 * (h : ℝ) ^ 2 * ∑ i ∈ support F, ((count F i - a : ℕ) : ℝ)) / F.card := by
  classical
  obtain ⟨G, M, huG, hnG, hrG, hcG, hM, hcount⟩ :=
    exists_exact_regularization hu hn a h ha hh hpow
  let q : ℝ := ((a : ℝ) + M) / ((F.card : ℝ) + M)
  have hq : HasFrequency G q := by
    intro p hp
    simp only [frequency, hcount p hp, hcG, Nat.cast_add]
    rfl
  have hqmem : q ∈ regularFrequencyValues :=
    commonFrequency_mem_regularFrequencyValues huG.separate hnG.separate hrG.separate
      (separate_separating G) hq.separate
  have hT : 0 < (F.card : ℝ) := by exact_mod_cast hn.nonempty.card_pos
  have hTM : 0 < (F.card : ℝ) + M := by positivity
  have hMa : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have haT : (a : ℝ) ≤ F.card := by
    obtain ⟨i, hi⟩ := hasNonempty_iff.mp hn
    exact_mod_cast (ha i hi).trans (count_le_card F i)
  have hMreal : (M : ℝ) ≤ 2 * (h : ℝ) ^ 2 *
      ∑ i ∈ support F, ((count F i - a : ℕ) : ℝ) := by exact_mod_cast hM
  refine ⟨q, hqmem, ?_, ?_⟩
  · change (a : ℝ) / F.card ≤ ((a : ℝ) + M) / ((F.card : ℝ) + M)
    apply (div_le_div_iff₀ hT hTM).2
    have h := mul_nonneg hMa (sub_nonneg.mpr haT)
    nlinarith
  · have hle : q ≤ ((a : ℝ) + M) / F.card := by
      exact div_le_div_of_nonneg_left (by positivity) hT (le_add_of_nonneg_right hMa)
    calc
      q ≤ ((a : ℝ) + M) / F.card := hle
      _ = (a : ℝ) / F.card + (M : ℝ) / F.card := add_div _ _ _
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hMreal hT.le) _

/-- A finite quantitative criterion for approaching a target regular frequency. -/
theorem exists_regular_frequency_near {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (a h : ℕ) (ha : ∀ i ∈ support F, a ≤ count F i)
    (hh : 2 ≤ h) (hpow : F.card ≤ 2 ^ (h - 1)) (b ε : ℝ)
    (herror : |(a : ℝ) / F.card - b| +
      (2 * (h : ℝ) ^ 2 * ∑ i ∈ support F, ((count F i - a : ℕ) : ℝ)) / F.card < ε) :
    ∃ q ∈ regularFrequencyValues, |q - b| < ε := by
  obtain ⟨q, hq, hlow, hhigh⟩ := exists_regular_frequency_between hu hn a h ha hh hpow
  refine ⟨q, hq, ?_⟩
  have habs : |q - (a : ℝ) / F.card| = q - (a : ℝ) / F.card := abs_of_nonneg (sub_nonneg.mpr hlow)
  have htriangle : |q - b| ≤ |q - (a : ℝ) / F.card| + |(a : ℝ) / F.card - b| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (q - (a : ℝ) / F.card) ((a : ℝ) / F.card - b)
  rw [habs] at htriangle
  linarith

/-- A nearly regular family can be corrected when its spread is small compared with the
    number of columns and the square of its logarithmic row count. -/
theorem regular_frequency_of_small_spread {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (b δ ε : ℝ) (hδ : ∀ i ∈ support F, |frequency F i - b| ≤ δ)
    (herror : δ * (1 + 4 * ((2 + Nat.log 2 F.card : ℕ) : ℝ) ^ 2 * (support F).card) < ε) :
    ∃ q ∈ regularFrequencyValues, |q - b| < ε := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (support F) (count F) (hasNonempty_iff.mp hn)
  let a := count F i₀
  let h := 2 + Nat.log 2 F.card
  have ha : ∀ i ∈ support F, a ≤ count F i := hmin
  have hh : 2 ≤ h := by omega
  have hpow : F.card ≤ 2 ^ (h - 1) := by
    have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) F.card
    have he : h - 1 = (Nat.log 2 F.card).succ := by omega
    rw [he]
    exact hp.le
  have hT : 0 < (F.card : ℝ) := by exact_mod_cast hn.nonempty.card_pos
  have hminfreq : |(a : ℝ) / F.card - b| ≤ δ := hδ i₀ hi₀
  have hsum : (∑ i ∈ support F, ((count F i - a : ℕ) : ℝ)) / F.card ≤
      (2 * δ) * (support F).card := by
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ _i ∈ support F, (2 * δ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Nat.cast_sub (ha i hi), sub_div]
        have hlow := (abs_le.mp hminfreq).1
        have hhigh := (abs_le.mp (hδ i hi)).2
        change (count F i : ℝ) / F.card - (a : ℝ) / F.card ≤ 2 * δ
        change frequency F i - (a : ℝ) / F.card ≤ 2 * δ
        linarith
      _ = _ := by simp [mul_comm]
  have hbudget : (2 * (h : ℝ) ^ 2 * ∑ i ∈ support F, ((count F i - a : ℕ) : ℝ)) / F.card ≤
      4 * (h : ℝ) ^ 2 * (support F).card * δ := by
    calc
      _ = (2 * (h : ℝ) ^ 2) * ((∑ i ∈ support F, ((count F i - a : ℕ) : ℝ)) / F.card) := by ring
      _ ≤ (2 * (h : ℝ) ^ 2) * ((2 * δ) * (support F).card) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  apply exists_regular_frequency_near hu hn a h ha hh hpow b ε
  have heq : δ + 4 * (h : ℝ) ^ 2 * (support F).card * δ =
      δ * (1 + 4 * (h : ℝ) ^ 2 * (support F).card) := by ring
  have he : |(a : ℝ) / F.card - b| +
      (2 * (h : ℝ) ^ 2 * ∑ i ∈ support F, ((count F i - a : ℕ) : ℝ)) / F.card ≤
      δ * (1 + 4 * (h : ℝ) ^ 2 * (support F).card) := by
    rw [← heq]
    exact add_le_add hminfreq hbudget
  exact he.trans_lt herror

end Frankl
