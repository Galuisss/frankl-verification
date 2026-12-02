import Frankl.MeasureRankTheorem

/-! The literal infimum over admissible Borel posterior laws in the paper. -/

noncomputable section

namespace Frankl

open Real Set Finset MeasureTheory Certificate

def rankReferenceMean : ℝ := baselineMean-1636/10^6

structure RankAdmissible (s : ℝ) (μ : Measure ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  unit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1
  mean : (∫ x, x ∂μ) = s
  entropy : 17/100 ≤ ∫ x, binEntropy x ∂μ

def measureRankValues (w s : ℝ) : Set ℝ :=
  {v | ∃ μ : Measure ℝ, RankAdmissible s μ ∧ measureRankFunctional μ w = v}

def measureRankInfimum (w s : ℝ) : ℝ := sInf (measureRankValues w s)

theorem rankReferenceMean_bounds : rankReferenceMean ∈ Icc (1/2:ℝ) (7/10) := by
  have hl := baseline_constant_bounds.1
  have hu := baseline_constant_bounds.2.1
  unfold rankReferenceMean
  constructor <;> linarith

theorem rankReferenceMean_entropy : 17/100 ≤ binEntropy rankReferenceMean := by
  let s := rankReferenceMean
  have hs := rankReferenceMean_bounds
  have hlog : (1/2:ℝ) ≤ log 2 := by
    have H := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at H
    exact H
  have H := strictConcave_binEntropy.concaveOn.2
    (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (show 0 ≤ 2*(1-s) by dsimp [s]; linarith [hs.2])
    (show 0 ≤ 2*s-1 by dsimp [s]; linarith [hs.1]) (by ring)
  simp only [smul_eq_mul] at H
  rw [show 2*(1-s)*(1/2)+(2*s-1)*1=s by ring] at H
  rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, binEntropy_two_inv, binEntropy_one] at H
  have hp := mul_nonneg (show 0 ≤ 1-s by dsimp [s]; linarith [hs.2]) (sub_nonneg.mpr hlog)
  change 17/100 ≤ binEntropy s
  dsimp [s] at H hp ⊢
  nlinarith only [H, hp, hs.2]

theorem rankReferenceMean_dirac_admissible :
    RankAdmissible rankReferenceMean (Measure.dirac rankReferenceMean) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simpa using (show rankReferenceMean ∈ Icc (0:ℝ) 1 from
      ⟨by linarith [rankReferenceMean_bounds.1], by linarith [rankReferenceMean_bounds.2]⟩)
  · simp
  · simpa using rankReferenceMean_entropy

theorem measureRankValues_nonempty {s : ℝ} (hne : ∃ μ, RankAdmissible s μ) (w : ℝ) :
    (measureRankValues w s).Nonempty := by
  obtain ⟨μ, hμ⟩ := hne
  exact ⟨measureRankFunctional μ w, μ, hμ, rfl⟩

theorem measureRankInfimum_le {s w : ℝ} {μ : Measure ℝ} (hμ : RankAdmissible s μ)
    (hb : BddBelow (measureRankValues w s)) :
    measureRankInfimum w s ≤ measureRankFunctional μ w :=
  csInf_le hb ⟨μ, hμ, rfl⟩

theorem measureRankInfimum_concave_of_bddBelow {s : ℝ}
    (hne : ∃ μ, RankAdmissible s μ)
    (hb : ∀ w ∈ Icc (0:ℝ) 1, BddBelow (measureRankValues w s)) :
    ConcaveOn ℝ (Icc 0 1) (fun w => measureRankInfimum w s) := by
  refine ⟨convex_Icc .., ?_⟩
  intro x hx y hy a b ha hb' hab
  simp only [smul_eq_mul]
  apply le_csInf (measureRankValues_nonempty hne _)
  rintro v ⟨μ, hμ, rfl⟩
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (measureRankInfimum_le hμ (hb x hx)) ha)
    (mul_le_mul_of_nonneg_left (measureRankInfimum_le hμ (hb y hy)) hb')).trans
      ((measureRankFunctional_concave μ).2 hx hy ha hb' hab)

theorem measureRankInfimum_node (hplanes : MeanPlaneBounds) (r : Fin 25) :
    rankLower r ≤ measureRankInfimum ((r:ℝ)/24) rankReferenceMean := by
  apply le_csInf (measureRankValues_nonempty ⟨_, rankReferenceMean_dirac_admissible⟩ _)
  rintro v ⟨μ, hμ, rfl⟩
  haveI := hμ.probability
  exact measure_rank_law_at_node_reference μ hμ.unit hμ.entropy
    (by rw [hμ.mean]; rfl) r (hplanes r)

theorem measureRankValues_bddBelow (hplanes : MeanPlaneBounds)
    {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    BddBelow (measureRankValues w rankReferenceMean) := by
  let l := min (rankLower (0 : Fin 25)) (rankLower (24 : Fin 25))
  refine ⟨l, ?_⟩
  rintro v ⟨μ, hμ, rfl⟩
  haveI := hμ.probability
  have hnode (r : Fin 25) := measure_rank_law_at_node_reference μ hμ.unit hμ.entropy
    (show baselineMean-1636/10^6 ≤ ∫ x, x ∂μ by rw [hμ.mean]; rfl) r (hplanes r)
  have h0 : l ≤ measureRankFunctional μ 0 := by
    exact (min_le_left _ _).trans (by simpa using hnode 0)
  have h1 : l ≤ measureRankFunctional μ 1 := by
    exact (min_le_right _ _).trans (by simpa using hnode 24)
  have H := (measureRankFunctional_concave μ).2
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (show 0 ≤ 1-w by linarith [hw.2]) hw.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at H
  calc
    l = (1-w)*l+w*l := by ring
    _ ≤ (1-w)*measureRankFunctional μ 0+w*measureRankFunctional μ 1 :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith [hw.2]))
        (mul_le_mul_of_nonneg_left h1 hw.1)
    _ ≤ measureRankFunctional μ w := H

theorem measureRankInfimum_concave (hplanes : MeanPlaneBounds) :
    ConcaveOn ℝ (Icc 0 1) (fun w => measureRankInfimum w rankReferenceMean) :=
  measureRankInfimum_concave_of_bddBelow ⟨_, rankReferenceMean_dirac_admissible⟩
    (fun _ hw => measureRankValues_bddBelow hplanes hw)

theorem measureRankInfimum_trapezoid (hplanes : MeanPlaneBounds) :
    41/80000000 ≤ (∑ j ∈ range 24,
      (measureRankInfimum ((j:ℝ)/24) rankReferenceMean+
        measureRankInfimum (((j+1:ℕ):ℝ)/24) rankReferenceMean))/(2*24) := by
  have H : (∑ j ∈ range 24, (rankNode j+rankNode (j+1))) ≤
      ∑ j ∈ range 24, (measureRankInfimum ((j:ℝ)/24) rankReferenceMean+
        measureRankInfimum (((j+1:ℕ):ℝ)/24) rankReferenceMean) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hnode (k : ℕ) (hk : k ≤ 24) : rankNode k ≤ measureRankInfimum ((k:ℝ)/24) rankReferenceMean := by
      let r : Fin 25 := ⟨k, by omega⟩
      have H := measureRankInfimum_node hplanes r
      rw [← rankNode_eq r] at H
      exact H
    exact add_le_add (hnode j (by omega)) (hnode (j+1) (by omega))
  have harea := rankNode_area
  norm_num at harea H ⊢
  linarith only [H, harea]

theorem measureRankInfimum_trapezoid_gt (hplanes : MeanPlaneBounds) :
    4/10^7 < (∑ j ∈ range 24,
      (measureRankInfimum ((j:ℝ)/24) rankReferenceMean+
        measureRankInfimum (((j+1:ℕ):ℝ)/24) rankReferenceMean))/(2*24) :=
  (by norm_num : (4/10^7:ℝ) < 41/80000000).trans_le (measureRankInfimum_trapezoid hplanes)

theorem measureRankInfimum_rank_bounds (hplanes : MeanPlaneBounds) {n : ℕ} (hn : 0 < n) :
    41/80000000 ≤ (∫ w in (0:ℝ)..1, measureRankInfimum w rankReferenceMean) ∧
      (∫ w in (0:ℝ)..1, measureRankInfimum w rankReferenceMean) ≤
        (∑ i ∈ range n, measureRankInfimum (((i:ℝ)+1)/(n+1)) rankReferenceMean)/n := by
  have H := integrating_ranks (measureRankInfimum_concave hplanes) hn (k := 24) (by decide) rankNode (by
    intro j hj
    let r : Fin 25 := ⟨j, by omega⟩
    have H := measureRankInfimum_node hplanes r
    rw [← rankNode_eq r] at H
    exact H)
  have harea := rankNode_area
  norm_num at harea H
  exact ⟨by linarith only [harea, H.1], H.2⟩

theorem measureRankInfimum_finite_certificate (hbox : CoarseFeatureBounds) :
    (∀ r : Fin 25, rankLower r ≤ measureRankInfimum ((r:ℝ)/24) rankReferenceMean) ∧
      4/10^7 < (∑ j ∈ range 24,
        (measureRankInfimum ((j:ℝ)/24) rankReferenceMean+
          measureRankInfimum (((j+1:ℕ):ℝ)/24) rankReferenceMean))/(2*24) :=
  ⟨measureRankInfimum_node (checked_rank_planes hbox),
    measureRankInfimum_trapezoid_gt (checked_rank_planes hbox)⟩

end Frankl
