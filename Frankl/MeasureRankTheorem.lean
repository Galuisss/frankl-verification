import Frankl.MeasureRankLaw
import Frankl.CheckedCatalogue

/-! Rank averaging for arbitrary posterior laws, with the checked certificate table. -/

noncomputable section

namespace Frankl

open Real Set Finset MeasureTheory Certificate

/-- Each position may have its own Borel probability law. -/
theorem measure_rank_average_of_planes (hplanes : MeanPlaneBounds)
    {n : ℕ} (hn : 0 < n) (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hunit : ∀ i < n, ∀ᵐ x ∂μ i, x ∈ Icc (0:ℝ) 1)
    (he : ∀ i < n, 17/100 ≤ ∫ x, binEntropy x ∂μ i)
    (hs : ∀ i < n, baselineMean-1636/10^6 ≤ ∫ x, x ∂μ i) :
    4/10^7 < (∑ i ∈ range n, measureRankFunctional (μ i) (((i:ℝ)+1)/(n+1)))/n := by
  have H := rank_mean_of_node_bounds hn (k := 24) (by decide)
    (fun i => measureRankFunctional (μ i)) rankNode
    (fun i _ => measureRankFunctional_concave (μ i)) (by
      intro i hi j hj
      let r : Fin 25 := ⟨j, by omega⟩
      have hnode := measure_rank_law_at_node_reference (μ i) (hunit i hi) (he i hi) (hs i hi) r (hplanes r)
      rw [← rankNode_eq r] at hnode
      exact hnode)
  norm_num only [Nat.cast_ofNat] at H
  have harea := rankNode_area
  norm_num at harea
  linarith only [H, harea]

/-- The rank budget remains positive with the mean tolerance used in the main theorem. -/
theorem measure_rank_positive_of_planes (hplanes : MeanPlaneBounds)
    {n : ℕ} (hn : 0 < n) (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hunit : ∀ i < n, ∀ᵐ x ∂μ i, x ∈ Icc (0:ℝ) 1)
    (he : ∀ i < n, 17/100 ≤ ∫ x, binEntropy x ∂μ i)
    (hs : ∀ i < n, baselineMean-1636/10^6-1/10^9 ≤ ∫ x, x ∂μ i) :
    0 < ∑ i ∈ range n, measureRankFunctional (μ i) (((i:ℝ)+1)/(n+1)) := by
  apply rank_positive_of_affine_bounds hn (fun i => measureRankFunctional (μ i))
    (fun i _ => measureRankFunctional_concave (μ i))
  intro i hi j hj
  let r : Fin 25 := ⟨j, by omega⟩
  have hnode := measure_rank_law_at_node (μ i) (hunit i hi) (he i hi) (hs i hi) r (hplanes r)
  rw [← rankNode_eq r] at hnode
  exact hnode

theorem measure_rank_average_of_feature_bounds (hbox : CoarseFeatureBounds)
    {n : ℕ} (hn : 0 < n) (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hunit : ∀ i < n, ∀ᵐ x ∂μ i, x ∈ Icc (0:ℝ) 1)
    (he : ∀ i < n, 17/100 ≤ ∫ x, binEntropy x ∂μ i)
    (hs : ∀ i < n, baselineMean-1636/10^6 ≤ ∫ x, x ∂μ i) :
    4/10^7 < (∑ i ∈ range n, measureRankFunctional (μ i) (((i:ℝ)+1)/(n+1)))/n :=
  measure_rank_average_of_planes (checked_rank_planes hbox) hn μ hunit he hs

theorem measure_rank_positive_of_feature_bounds (hbox : CoarseFeatureBounds)
    {n : ℕ} (hn : 0 < n) (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hunit : ∀ i < n, ∀ᵐ x ∂μ i, x ∈ Icc (0:ℝ) 1)
    (he : ∀ i < n, 17/100 ≤ ∫ x, binEntropy x ∂μ i)
    (hs : ∀ i < n, baselineMean-1636/10^6-1/10^9 ≤ ∫ x, x ∂μ i) :
    0 < ∑ i ∈ range n, measureRankFunctional (μ i) (((i:ℝ)+1)/(n+1)) :=
  measure_rank_positive_of_planes (checked_rank_planes hbox) hn μ hunit he hs

end Frankl
