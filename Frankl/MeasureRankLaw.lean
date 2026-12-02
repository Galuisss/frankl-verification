import Frankl.MeasureRankIntegrals

/-! The rank certificate for arbitrary Borel posterior laws. -/

noncomputable section

namespace Frankl

open Real Set Finset MeasureTheory Certificate

theorem measureRankFunctional_concave (μ : Measure ℝ) :
    ConcaveOn ℝ (Icc 0 1) (measureRankFunctional μ) := by
  refine ⟨convex_Icc .., ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, measureRankFunctional]
  let c := 273024/10^5*(measurePairMean μ (fun x y => binEntropy (x*y))-(∫ x, binEntropy x ∂μ))
    +(3917801/10^6)*measureLocalFloor μ
    -2*(3917801/10^6)*(baselineMean-∫ x, x ∂μ)*(∫ x, binEntropy x ∂μ)
  change a*(c+_+_+_)+b*(c+_+_+_) ≤ c+_+_+_
  rw [show b=1-a by linarith]
  exact le_of_eq (by ring)

theorem measure_rank_law_at_node_slack (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hx : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (η : ℝ) (hη : 0 ≤ η) (he : 17/100 ≤ ∫ x, binEntropy x ∂μ)
    (hs : baselineMean-1636/10^6-η ≤ ∫ x, x ∂μ) (r : Fin 25)
    (hplanes : ∀ c : Fin 173, ∃ P : Plane, P.Feasible (3917801/10^6) ∧
      -120 ≤ P.M ∧ P.M ≤ 2260333/10^6 ∧ ∀ x ∈ Icc (0:ℝ) 1,
        rankLower r ≤ ∑ j, P.coeff baselineMean (baselineMean-1636/10^6) baselineQ (17/100)
          (273024/10^5) (3917801/10^6) ((r:ℝ)/24) (momentEdge c) (momentEdge (c+1)) j*features x j) :
    rankLower r-134*η ≤ measureRankFunctional μ ((r:ℝ)/24) := by
  let e := ∫ x, binEntropy x ∂μ
  let t := ∫ x, phi x ∂μ
  let s := ∫ x, x ∂μ
  let U := measurePairMean μ fun x y => binEntropy (x*y)
  let loss := measurePairMean μ deficit
  let P₀ := baselineQ*t^2-loss
  have hiφ := rank_integrable_phi hx
  have hie := rank_integrable_entropy hx
  have hiD := rank_integrable_residual hx
  have hiA := rank_integrable_improvement hx
  have ht : 41/320 ≤ t := by
    have H := integral_mono_ae hie ((hiφ.const_mul (4/5)).add (integrable_const (27/400))) (by
      filter_upwards [hx] with x h
      exact entropy_le_phi h)
    simp only [Pi.add_apply] at H
    rw [integral_add (hiφ.const_mul _) (integrable_const _), integral_const_mul] at H
    simp only [integral_const, probReal_univ, one_smul] at H
    change _ ≤ e at he
    change e ≤ 4/5*t+27/400 at H
    linarith
  have ht' : t ≤ 1 := by
    have H := integral_mono_ae hiφ (integrable_const 1) (by
      filter_upwards [hx] with x h
      exact (phi_unit h).2)
    simpa only [t, integral_const, probReal_univ, one_smul] using H
  have he' : e ≤ 1 := by
    have H := integral_mono_ae hie (integrable_const (log 2))
      (Filter.Eventually.of_forall (fun _ => binEntropy_le_log_two))
    simp only [integral_const, probReal_univ, one_smul] at H
    change e ≤ log 2 at H
    linarith [log_two_lt_d9]
  obtain ⟨c, ha, hb⟩ := momentCells_cover ht ht'
  obtain ⟨P, hP, hMl, hMu, HPL⟩ := hplanes c
  let a := momentEdge c
  let b := momentEdge (c+1)
  let w := (r:ℝ)/24
  have hQ : 0 ≤ baselineQ := by linarith [baseline_constant_bounds.2.2.1]
  have hw : w ≤ 1 := by
    dsimp [w]
    rw [div_le_one (by norm_num)]
    exact_mod_cast (show r.val ≤ 24 by omega)
  have hres := measure_residual_lower hx
  change t*(∫ x, residualFeature x ∂μ) ≤ P₀ at hres
  have hD : 0 ≤ ∫ x, residualFeature x ∂μ := integral_nonneg_of_ae (by
    filter_upwards [hx] with x h
    exact (residualFeature_bounds h).1)
  have hA : 0 ≤ ∫ x, improvement x ∂μ := integral_nonneg_of_ae (by
    filter_upwards [hx] with x h
    exact improvement_nonneg h)
  have hcost := measure_deficit_as_cost hx
  change loss=2*s*e-U at hcost
  let Gc := P₀+baselineQ*(2*t*(∫ x, improvement x ∂μ)-(∫ x, improvement x^2 ∂μ))
  let Gt := P₀+baselineQ*((∫ x, tableAmplitude x ∂μ)^2-t^2)
  let Ga := (∫ x, amplitude x ∂μ)^2
  have hmax : measureLocalFloor μ = max (max Gc Gt) Ga := rfl
  have H := P.lower (m:=baselineMean) (s:=s) (Q:=baselineQ) (z:=17/100)
    (lam:=273024/10^5) (mu:=3917801/10^6) (a:=a) (b:=b) (w:=w) (e:=e) (t:=t)
    (d:=∫ x, residualFeature x ∂μ) (E:=∫ x, earlyPotential x ∂μ) (N:=∫ x, latePotential x ∂μ)
    (A:=∫ x, improvement x ∂μ) (A₂:=∫ x, improvement x^2 ∂μ)
    (T:=∫ x, tableAmplitude x ∂μ) (B:=∫ x, amplitude x ∂μ) (P₀:=P₀) (U:=U) (G:=measureLocalFloor μ)
    hP hQ hw (by norm_num) he ha hb hA
    ((mul_le_mul_of_nonneg_right ha hD).trans hres) (by dsimp [P₀]; linarith)
    (by rw [hmax]; exact (le_max_left Gc Gt).trans (le_max_left ..))
    (by rw [hmax]; exact (le_max_right Gc Gt).trans (le_max_left ..))
    (by rw [hmax]; exact le_max_right ..)
  have Hbase := measure_plane_lower hx HPL
  have hmf (j) := congrFun (integral_rank_features hx) j
  simp only [hmf] at Hbase
  rw [P.change_reference (s₀:=baselineMean-1636/10^6)] at H
  have hslack : -(134*η) ≤
      (2*(273024/10^5+3917801/10^6)*e-P.M)*(s-(baselineMean-1636/10^6)) := by
    have h₁ : 0 ≤ 2*(273024/10^5+3917801/10^6)*e-P.M := by linarith
    have h₂ : 2*(273024/10^5+3917801/10^6)*e-P.M ≤ 134 := by linarith
    have h₃ : 0 ≤ s-(baselineMean-1636/10^6)+η := by change _ ≤ s at hs; linarith
    nlinarith [mul_nonneg h₁ h₃, mul_nonneg (sub_nonneg.mpr h₂) hη]
  apply le_trans _ H
  linarith only [Hbase, hslack]


theorem measure_rank_law_at_node (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hx : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (he : 17/100 ≤ ∫ x, binEntropy x ∂μ)
    (hs : baselineMean-1636/10^6-1/10^9 ≤ ∫ x, x ∂μ) (r : Fin 25)
    (hplanes : ∀ c : Fin 173, ∃ P : Plane, P.Feasible (3917801/10^6) ∧
      -120 ≤ P.M ∧ P.M ≤ 2260333/10^6 ∧ ∀ x ∈ Icc (0:ℝ) 1,
        rankLower r ≤ ∑ j, P.coeff baselineMean (baselineMean-1636/10^6) baselineQ (17/100)
          (273024/10^5) (3917801/10^6) ((r:ℝ)/24) (momentEdge c) (momentEdge (c+1)) j*features x j) :
    rankLower r-134/10^9 ≤ measureRankFunctional μ ((r:ℝ)/24) := by
  simpa only [← mul_div_assoc, mul_one] using
    measure_rank_law_at_node_slack μ hx (1/10^9) (by norm_num) he hs r hplanes

theorem measure_rank_law_at_node_reference (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hx : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (he : 17/100 ≤ ∫ x, binEntropy x ∂μ)
    (hs : baselineMean-1636/10^6 ≤ ∫ x, x ∂μ) (r : Fin 25)
    (hplanes : ∀ c : Fin 173, ∃ P : Plane, P.Feasible (3917801/10^6) ∧
      -120 ≤ P.M ∧ P.M ≤ 2260333/10^6 ∧ ∀ x ∈ Icc (0:ℝ) 1,
        rankLower r ≤ ∑ j, P.coeff baselineMean (baselineMean-1636/10^6) baselineQ (17/100)
          (273024/10^5) (3917801/10^6) ((r:ℝ)/24) (momentEdge c) (momentEdge (c+1)) j*features x j) :
    rankLower r ≤ measureRankFunctional μ ((r:ℝ)/24) := by
  simpa using measure_rank_law_at_node_slack μ hx 0 (by norm_num) he
    (by simpa using hs) r hplanes

end Frankl
