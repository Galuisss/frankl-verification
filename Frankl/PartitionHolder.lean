import Frankl.PartitionScalar

/-! Finite Hölder interpolation and the parameters used in the generating-function bound. -/

noncomputable section

namespace Frankl

/-- Finite weighted geometric-mean Hölder inequality. -/
theorem finite_weighted_holder {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∑ i ∈ S, (f i) ^ a * (g i) ^ (1 - a) ≤
      (∑ i ∈ S, f i) ^ a * (∑ i ∈ S, g i) ^ (1 - a) := by
  have hc : 0 < 1 - a := by linarith
  have hpq : a⁻¹.HolderConjugate (1 - a)⁻¹ := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_inv₀ ha).mpr ha1, ?_⟩
    simp
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq
    (fun i hi => Real.rpow_nonneg (hf i hi) a)
    (fun i hi => Real.rpow_nonneg (hg i hi) (1 - a))
  have hsumf : (∑ i ∈ S, ((f i) ^ a) ^ a⁻¹) = ∑ i ∈ S, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hf i hi), mul_inv_cancel₀ ha.ne', Real.rpow_one]
  have hsumg : (∑ i ∈ S, ((g i) ^ (1 - a)) ^ (1 - a)⁻¹) = ∑ i ∈ S, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hg i hi), mul_inv_cancel₀ hc.ne', Real.rpow_one]
  simpa only [hsumf, hsumg, one_div, inv_inv] using h

def partitionS (t : ℝ) : ℝ := t / (1 + t)

def partitionAlpha (t : ℝ) : ℝ := Real.log t / Real.log (partitionS t)

theorem partitionS_pos {t : ℝ} (ht : 0 < t) : 0 < partitionS t := div_pos ht (by linarith)

theorem partitionS_lt {t : ℝ} (ht : 0 < t) : partitionS t < t := by
  apply (div_lt_iff₀ (by linarith : 0 < 1 + t)).2
  nlinarith

theorem partitionAlpha_mem {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 < partitionAlpha t ∧ partitionAlpha t < 1 := by
  have hs := partitionS_pos ht
  have hst := partitionS_lt ht
  have hlogt := Real.log_neg ht ht1
  have hlogs := Real.log_neg hs (hst.trans ht1)
  have hmono := Real.log_lt_log hs hst
  constructor
  · exact div_pos_of_neg_of_neg hlogt hlogs
  · exact (div_lt_iff_of_neg hlogs).2 (by simpa only [one_mul] using hmono)

theorem log_partitionS {t : ℝ} (ht : 0 < t) :
    Real.log (partitionS t) = Real.log t - Real.log (1 + t) := by
  rw [partitionS, Real.log_div ht.ne' (by linarith : 1 + t ≠ 0)]

theorem partition_exponent_identity {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (1 - partitionAlpha t) * downsetExponent (1 / t) = downsetExponent t := by
  have hs := partitionS_pos ht
  have hs1 := (partitionS_lt ht).trans ht1
  have hlogs : Real.log (partitionS t) ≠ 0 := (Real.log_neg hs hs1).ne
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hfrac : 1 + 1 / t = (1 + t) / t := by field_simp; ring
  have hloginv : Real.log (1 + 1 / t) = Real.log (1 + t) - Real.log t := by
    rw [hfrac, Real.log_div (by linarith : 1 + t ≠ 0) ht.ne']
  have hdiff : Real.log t - Real.log (1 + t) ≠ 0 := by
    rwa [← log_partitionS ht]
  unfold partitionAlpha downsetExponent
  rw [hloginv, log_partitionS ht]
  field_simp
  ring

/-- The interval probability and complementary downset weight interpolate to t^|C|. -/
theorem partition_holder_factorization {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (c b : ℕ) :
    t ^ c = ((partitionS t) ^ c * (1 - partitionS t) ^ b) ^ partitionAlpha t *
      (t⁻¹ ^ b) ^ (1 - partitionAlpha t) := by
  have hs := partitionS_pos ht
  have hs1 := (partitionS_lt ht).trans ht1
  have hsc : 0 < 1 - partitionS t := by linarith
  have hlogs : Real.log (partitionS t) ≠ 0 := (Real.log_neg hs hs1).ne
  have hcomp : 1 - partitionS t = partitionS t / t := by
    unfold partitionS
    field_simp
    ring
  have hlogcomp : Real.log (1 - partitionS t) = Real.log (partitionS t) - Real.log t := by
    rw [hcomp, Real.log_div hs.ne' ht.ne']
  have hαlog : Real.log (partitionS t) * partitionAlpha t = Real.log t := by
    unfold partitionAlpha
    field_simp
  have hmpos : 0 < (partitionS t) ^ c * (1 - partitionS t) ^ b := by positivity
  have hgpos : 0 < t⁻¹ ^ b := by positivity
  symm
  rw [Real.rpow_def_of_pos hmpos, Real.rpow_def_of_pos hgpos, ← Real.exp_add]
  calc
    _ = Real.exp ((c : ℝ) * Real.log t) := by
      congr 1
      rw [Real.log_mul (pow_ne_zero _ hs.ne') (pow_ne_zero _ hsc.ne'),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, hlogcomp]
      calc
        _ = (c : ℝ) * (Real.log (partitionS t) * partitionAlpha t) +
            (b : ℝ) * (Real.log (partitionS t) * partitionAlpha t - Real.log t) := by ring
        _ = _ := by rw [hαlog]; ring
    _ = t ^ c := by rw [← Real.log_pow]; exact Real.exp_log (pow_pos ht _)

end Frankl
