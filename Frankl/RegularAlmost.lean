import Frankl.RegularCalibrationMasks
import Frankl.RegularEncoder
import Frankl.RegularRareBase

/-! Assemble the short marker schedules and encoder into a nearly regular family. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Finite form of the approximate regularization stage. -/
theorem exists_nearly_regular_image {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (b : ℝ) (hb : b < 1)
    (hupper : ∀ i ∈ support F, frequency F i ≤ b)
    (markers : Fin (k + 1) → α)
    (hmarkers : ∀ j, 1 - frequency F (markers j) =
      Real.exp (-markerWeight N (Nat.log N k + j.val))) :
    ∃ d : ℕ, ∃ G : Family (EncoderOutput F (Fin k) (Fin d)),
      (d : ℝ) ≤ (2 * (-Real.log (1 - b)) + N) * k ∧
      UnionClosed G ∧ HasNonempty G ∧
      (∀ p ∈ support G, |frequency G p - b| ≤
        (N : ℝ)⁻¹ ^ (Nat.log N k + k) +
        (Fintype.card (EncoderCopies (Fin k) (Fin d)) : ℝ) * (support F).card * b ^ k) ∧
      (support G).card ≤ Fintype.card (EncoderCopies (Fin k) (Fin d)) * (support F).card * k ∧
      Real.log (G.card : ℝ) ≤ Fintype.card (EncoderCopies (Fin k) (Fin d)) * Real.log F.card := by
  classical
  obtain ⟨d, masks, hd, hcal⟩ := exists_calibrated_masks hn hN hk b hb hupper markers hmarkers
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let G := encoderImage (R := Fin k) F masks
  refine ⟨d, G, hd, hu.encoderImage masks, encoderImage_hasNonempty hn masks, ?_, ?_, ?_⟩
  · intro p hp
    have he := encoderImage_frequency_error (R := Fin k) hn.nonempty masks b (fun i => (hcal i).1) p
    have hl := (hcal p.2.1).2.1
    have hh := (hcal p.2.1).2.2
    let φ := 1 - (1 - frequency F p.2.1.val) * readingAbsenceProbability F (masks p.2.1)
    have hφ : |φ - b| ≤ (N : ℝ)⁻¹ ^ (Nat.log N k + k) := by
      rw [abs_sub_comm, abs_of_nonneg hl]
      exact hh
    have htriangle := abs_sub_le (frequency G p) φ b
    have hsum := add_le_add he hφ
    simp only [Fintype.card_fin] at hsum
    linarith
  · simpa only [Fintype.card_fin] using encoderImage_support_card_le (R := Fin k) F masks
  · exact log_encoderImage_card_le hn masks

/-- The marker at a chosen scale has precisely the required log-absence weight. -/
theorem rareMarkerBase_marker_absence {F : Family α} (hn : F.Nonempty) (j₀ k : ℕ) (r : Fin (k + 1)) :
    1 - frequency (rareMarkerBase F j₀ k) (r, none) =
      Real.exp (-markerWeight F.card (j₀ + r.val)) := by
  have hNp : (0 : ℝ) < F.card := by exact_mod_cast hn.card_pos
  rw [rareMarkerBase, frequency_familyProduct (fun s => rareMarkerFactor_nonempty F _)]
  simp only [rareMarkerFactor, markerFamily_frequency_none, copiesOnNat_card, Nat.cast_pow]
  rw [markerWeight, Real.exp_neg, Real.exp_log (by positivity), inv_pow]
  field_simp
  ring

/-- The raised target associated with the coarsest marker. -/
def regularTarget (F : Family α) (b : ℝ) (k : ℕ) : ℝ :=
  max b (maxFrequency F + (1 - maxFrequency F) / ((F.card : ℝ) ^ Nat.log F.card k + 1))

theorem regularTarget_lt_one {F : Family α} (hn : HasNonempty F) {b : ℝ}
    (hpb : maxFrequency F ≤ b) (hb : b < 1) (k : ℕ) : regularTarget F b k < 1 := by
  have hN : (1 : ℝ) ≤ F.card := by exact_mod_cast hn.nonempty.card_pos
  have hpow : (1 : ℝ) ≤ (F.card : ℝ) ^ Nat.log F.card k := one_le_pow₀ hN
  have hnum : 0 < 1 - maxFrequency F := by linarith
  have hdiv : (1 - maxFrequency F) / ((F.card : ℝ) ^ Nat.log F.card k + 1) < 1 - maxFrequency F := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  apply max_lt hb
  linarith

theorem card_ge_two_of_maxFrequency_lt_one {F : Family α} (hn : HasNonempty F)
    (hp : maxFrequency F < 1) : 2 ≤ F.card := by
  have hN := hn.nonempty.card_pos
  by_contra htwo
  have hcard : F.card = 1 := by omega
  obtain ⟨i, hi⟩ := hasNonempty_iff.mp hn
  have hcount : count F i = 1 := by
    have hc := count_pos_iff.mpr hi
    have hle := count_le_card F i
    omega
  have hfreq : frequency F i = 1 := by simp [frequency, hcount, hcard]
  have hle := frequency_le_maxFrequency hi
  rw [hfreq] at hle
  linarith

/-- The raised targets approach b at least as fast as N/k. -/
theorem regularTarget_gap {F : Family α} (hn : HasNonempty F) {b : ℝ}
    (hpb : maxFrequency F ≤ b) (hN : 2 ≤ F.card) (k : ℕ) (hk : 0 < k) :
    0 ≤ regularTarget F b k - b ∧ regularTarget F b k - b ≤ (F.card : ℝ) / k := by
  have hNp : (0 : ℝ) < F.card := by exact_mod_cast hn.nonempty.card_pos
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hN1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hn.nonempty.card_pos
  have hpow := Nat.lt_pow_succ_log_self (by omega : 1 < F.card) k
  have hpowr : (k : ℝ) < (F.card : ℝ) ^ Nat.log F.card k * F.card := by
    exact_mod_cast (show k < F.card ^ Nat.log F.card k * F.card by simpa [pow_succ] using hpow)
  let q : ℝ := 1 / ((F.card : ℝ) ^ Nat.log F.card k + 1)
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ (F.card : ℝ) / k := by
    apply (div_le_div_iff₀ (by positivity) hkp).2
    nlinarith
  have hP : maxFrequency F + (1 - maxFrequency F) / ((F.card : ℝ) ^ Nat.log F.card k + 1) ≤
      b + (F.card : ℝ) / k := by
    have heq : (1 - maxFrequency F) / ((F.card : ℝ) ^ Nat.log F.card k + 1) =
        (1 - maxFrequency F) * q := by dsimp [q]; ring
    rw [heq]
    have hprod := mul_nonneg (maxFrequency_nonneg F) hq0
    nlinarith only [hprod, hpb, hq]
  constructor
  · exact sub_nonneg.mpr (le_max_left _ _)
  · have htarget : regularTarget F b k ≤ b + (F.card : ℝ) / k :=
      max_le (le_add_of_nonneg_right (by positivity)) hP
    linarith

/-- Uniform polynomial bounds for the number of base columns and the logarithmic row count. -/
theorem rareMarkerBase_polynomial_bounds {F : Family α} (hn : F.Nonempty) (k : ℕ) :
    let B := rareMarkerBase F (Nat.log F.card k) k
    ((support B).card : ℝ) ≤ (2 * (support F).card + 1 : ℝ) * ((k : ℝ) + 1) ^ 2 ∧
    Real.log (B.card : ℝ) ≤ (2 * Real.log F.card + Real.log 2) * ((k : ℝ) + 1) ^ 2 := by
  dsimp only
  have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hlogself : (Nat.log F.card k : ℝ) ≤ k := by exact_mod_cast Nat.log_le_self F.card k
  have hj : (Nat.log F.card k : ℝ) + k ≤ 2 * ((k : ℝ) + 1) := by linarith
  have hn0 : (0 : ℝ) ≤ (support F).card := Nat.cast_nonneg _
  have hN : (1 : ℝ) ≤ F.card := by exact_mod_cast hn.card_pos
  have hlog0 : 0 ≤ Real.log F.card := Real.log_nonneg hN
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  constructor
  · have hnat := rareMarkerBase_support_card_le hn (Nat.log F.card k) k
    have hreal : ((support (rareMarkerBase F (Nat.log F.card k) k)).card : ℝ) ≤
        ((k : ℝ) + 1) * (((Nat.log F.card k : ℝ) + k) * (support F).card + 1) := by exact_mod_cast hnat
    have hinner : ((Nat.log F.card k : ℝ) + k) * (support F).card + 1 ≤
        (2 * (support F).card + 1 : ℝ) * ((k : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hj hn0
      nlinarith only [hmul, hx]
    calc
      _ ≤ _ := hreal
      _ ≤ ((k : ℝ) + 1) * ((2 * (support F).card + 1) * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by ring
  · have hlog := log_rareMarkerBase_card_le hn (Nat.log F.card k) k
    have hlog' : Real.log ((rareMarkerBase F (Nat.log F.card k) k).card : ℝ) ≤
        ((k : ℝ) + 1) * (((Nat.log F.card k : ℝ) + k) * Real.log F.card + Real.log 2) := by
      simpa only [Nat.cast_add] using hlog
    have hinner : ((Nat.log F.card k : ℝ) + k) * Real.log F.card + Real.log 2 ≤
        (2 * Real.log F.card + Real.log 2) * ((k : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hj hlog0
      have htwo := mul_le_mul_of_nonneg_right hx hlog2
      nlinarith only [hmul, htwo]
    calc
      _ ≤ _ := hlog'
      _ ≤ ((k : ℝ) + 1) * ((2 * Real.log F.card + Real.log 2) * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by ring

end Frankl
