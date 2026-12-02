import Frankl.MeasureRankPieces

/-! Integrability of every feature under arbitrary probability laws supported on [0,1]. -/

noncomputable section

namespace Frankl

open Real Set MeasureTheory

@[fun_prop] theorem rank_phi_continuous : Continuous phi := by
  unfold phi diagonalInput baseResponse
  fun_prop

@[fun_prop] theorem rank_deficit_continuous : Continuous (fun z : ℝ × ℝ => deficit z.1 z.2) := by
  unfold deficit
  fun_prop

@[fun_prop] theorem rank_calibrated_measurable : Measurable calibratedResponse := by
  unfold calibratedResponse
  refine Measurable.ite measurableSet_Icc measurable_id ?_
  refine Measurable.ite measurableSet_Ioc ?_ ?_
  · unfold circleResponse
    fun_prop
  · unfold baseResponse
    fun_prop

@[fun_prop] theorem rank_residual_measurable : Measurable residualFeature := by
  unfold residualFeature deficit
  fun_prop

@[fun_prop] theorem rank_improvement_measurable : Measurable improvement := by
  unfold improvement jointInput
  fun_prop

@[fun_prop] theorem rank_amplitude_measurable : Measurable amplitude := by
  unfold amplitude arcBand
  refine Measurable.ite measurableSet_Icc ?_ ?_
  · unfold deficit
    fun_prop
  · fun_prop

@[fun_prop] theorem rank_late_continuous : Continuous latePotential := by
  unfold latePotential
  apply Continuous.finset_inf'_apply
  intro j hj
  fun_prop

theorem rank_improvement_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ improvement x ∧ improvement x ≤ 1 := by
  refine ⟨improvement_nonneg hx, ?_⟩
  have hlog : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hsqrt : sqrt (binEntropy (jointInput calibratedResponse x x) / log 2) ≤ 1 :=
    sqrt_le_one.mpr ((div_le_one hlog).2 binEntropy_le_log_two)
  have hφ := (phi_unit hx).1
  unfold improvement
  nlinarith only [hsqrt, hφ]

theorem rank_residual_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ residualFeature x ∧ residualFeature x ≤ baselineQ := by
  have h := residualFeature_bounds hx
  have hQ : 0 ≤ baselineQ := (by linarith [baseline_constant_bounds.2.2.1])
  refine ⟨h.1, h.2.trans ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (phi_unit hx).2 hQ

theorem rank_ratio_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ deficit x x / phi x ∧ deficit x x / phi x ≤ baselineQ := by
  have hQ : 0 ≤ baselineQ := (by linarith [baseline_constant_bounds.2.2.1])
  have hφ := phi_unit hx
  have h := (residualFeature_bounds hx).1
  unfold residualFeature at h
  refine ⟨div_nonneg (deficit_diag_nonneg hx) hφ.1, ?_⟩
  have htop : baselineQ * phi x ≤ baselineQ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hφ.2 hQ
  linarith

theorem rank_amplitude_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ amplitude x ∧ amplitude x ≤ sqrt (3 * baselineQ) := by
  have hQ : 0 ≤ baselineQ := (by linarith [baseline_constant_bounds.2.2.1])
  have hφ := phi_unit hx
  have hd := rank_residual_bounds hx
  have hA := rank_improvement_bounds hx
  have hD := deficit_diag_nonneg hx
  unfold amplitude
  split_ifs
  · exact ⟨sqrt_nonneg _, sqrt_le_sqrt (by linarith)⟩
  · have hsum0 : 0 ≤ residualFeature x + 2 * baselineQ * improvement x :=
      add_nonneg hd.1 (mul_nonneg (mul_nonneg (by norm_num) hQ) hA.1)
    have hsum1 : residualFeature x + 2 * baselineQ * improvement x ≤ 3 * baselineQ := by
      have h := mul_le_mul_of_nonneg_left hA.2 (show 0 ≤ 2 * baselineQ by positivity)
      nlinarith only [h, hd.2]
    have hinside : phi x * (residualFeature x + 2 * baselineQ * improvement x) ≤ 3 * baselineQ :=
      (mul_le_of_le_one_left hsum0 hφ.2).trans hsum1
    exact ⟨sqrt_nonneg _, sqrt_le_sqrt hinside⟩

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem rank_integrable_of_measurable_bounded (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hb
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [hunit] with x hx
  simpa only [Real.norm_eq_abs] using hC x hx

theorem rank_integrable_of_continuous (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  apply rank_integrable_of_measurable_bounded hunit hf.measurable
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf.abs.continuousOn
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩

theorem rank_unit_product_ae (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂μ.prod μ, z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [hunit] with x hx
  filter_upwards [hunit] with y hy
  exact ⟨hx, hy⟩

theorem rank_integrable_product_continuous (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f (μ.prod μ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hf.norm.continuousOn
  apply Integrable.of_bound hf.measurable.aestronglyMeasurable C
  filter_upwards [rank_unit_product_ae hunit] with z hz
  exact hC (mem_image_of_mem _ hz)

theorem rank_integrable_id (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable (fun x : ℝ => x) μ :=
  rank_integrable_of_continuous hunit continuous_id

theorem rank_integrable_entropy (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable binEntropy μ :=
  rank_integrable_of_continuous hunit binEntropy_continuous

theorem rank_integrable_phi (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable phi μ :=
  rank_integrable_of_continuous hunit rank_phi_continuous

theorem rank_integrable_residual (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable residualFeature μ := by
  apply rank_integrable_of_measurable_bounded hunit rank_residual_measurable
  exact ⟨baselineQ, fun x hx => by rw [abs_of_nonneg (rank_residual_bounds hx).1]; exact (rank_residual_bounds hx).2⟩

theorem rank_integrable_ratio (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => deficit x x / phi x) μ := by
  apply rank_integrable_of_measurable_bounded hunit (by unfold deficit; fun_prop)
  exact ⟨baselineQ, fun x hx => by rw [abs_of_nonneg (rank_ratio_bounds hx).1]; exact (rank_ratio_bounds hx).2⟩

theorem rank_integrable_improvement (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable improvement μ := by
  apply rank_integrable_of_measurable_bounded hunit rank_improvement_measurable
  exact ⟨1, fun x hx => by rw [abs_of_nonneg (rank_improvement_bounds hx).1]; exact (rank_improvement_bounds hx).2⟩

theorem rank_integrable_improvement_sq (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => improvement x ^ 2) μ := by
  apply rank_integrable_of_measurable_bounded hunit (by fun_prop)
  refine ⟨1, ?_⟩
  intro x hx
  rw [abs_of_nonneg (sq_nonneg _)]
  have h := rank_improvement_bounds hx
  nlinarith only [h.1, h.2, mul_nonneg h.1 (sub_nonneg.mpr h.2)]

theorem rank_integrable_early (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable earlyPotential μ :=
  rank_integrable_of_measurable_bounded hunit earlyPotential_measurable_bounded.1 earlyPotential_measurable_bounded.2

theorem rank_integrable_late (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable latePotential μ :=
  rank_integrable_of_continuous hunit rank_late_continuous

theorem rank_integrable_table (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable tableAmplitude μ :=
  rank_integrable_of_measurable_bounded hunit tableAmplitude_measurable_bounded.1 tableAmplitude_measurable_bounded.2

theorem rank_integrable_amplitude (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable amplitude μ := by
  apply rank_integrable_of_measurable_bounded hunit rank_amplitude_measurable
  exact ⟨sqrt (3 * baselineQ), fun x hx => by rw [abs_of_nonneg (rank_amplitude_bounds hx).1]; exact (rank_amplitude_bounds hx).2⟩

theorem rank_integrable_deficit (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    Integrable (fun z : ℝ × ℝ => deficit z.1 z.2) (μ.prod μ) :=
  rank_integrable_product_continuous hunit rank_deficit_continuous

theorem rank_integrable_union_entropy (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    Integrable (fun z : ℝ × ℝ => binEntropy (z.1 * z.2)) (μ.prod μ) :=
  rank_integrable_product_continuous hunit (by fun_prop)

theorem rank_features_integrable (hunit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    ∀ j : Fin 11, Integrable (fun x => features x j) μ := by
  intro j
  fin_cases j
  · simpa [features] using (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) μ)
  · simpa [features] using rank_integrable_id hunit
  · simpa [features] using rank_integrable_entropy hunit
  · simpa [features] using rank_integrable_phi hunit
  · simpa [features] using rank_integrable_residual hunit
  · simpa [features] using (rank_integrable_early hunit).add (integrable_const (8 : ℝ))
  · simpa [features] using (rank_integrable_late hunit).add (integrable_const (8 : ℝ))
  · simpa [features] using rank_integrable_improvement hunit
  · simpa [features] using rank_integrable_improvement_sq hunit
  · simpa [features] using rank_integrable_table hunit
  · simpa [features] using rank_integrable_amplitude hunit

end Frankl
