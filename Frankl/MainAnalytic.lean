import Frankl.ProtocolChoice
import Frankl.TailBound
import Frankl.BudgetMain

namespace Frankl
open FiniteLaw Real Set Certificate
noncomputable section

def MeanPlaneBounds : Prop :=
  ∀ (r : Fin 25) (c : Fin 173), ∃ P : Plane, P.Feasible (3917801/10^6) ∧
    -120 ≤ P.M ∧ P.M ≤ 2260333/10^6 ∧ ∀ x ∈ Icc (0:ℝ) 1,
      rankLower r ≤ ∑ j, P.coeff baselineMean (baselineMean-1636/10^6) baselineQ (17/100)
        (273024/10^5) (3917801/10^6) ((r:ℝ)/24) (momentEdge c) (momentEdge (c+1)) j*features x j

theorem rankNode_eq (r : Fin 25) : rankNode r = rankLower r := by
  fin_cases r <;> norm_num [rankNode,rankLower,rankEntries]


namespace FiniteLaw
variable {Ω A : Type} [Fintype Ω] [Fintype A]

theorem mean_map_comp (p : FiniteLaw Ω) (f : Ω → A) (g : A → ℝ) : (p.map f).mean g = p.mean (g ∘ f) :=
  p.sum_map f g

theorem pairMean_map_comp (p : FiniteLaw Ω) (f : Ω → A) (g : A → A → ℝ) :
    pairMean (p.map f) g = pairMean p (fun x y => g (f x) (f y)) := by
  unfold pairMean; simp only [mean_map_comp,Function.comp_apply,Function.comp_def]

theorem residualMean_map (p : FiniteLaw Ω) (f : Ω → A) (x : A → ℝ) :
    (p.map f).residualMean x = p.residualMean (x ∘ f) := by
  simp only [residualMean,mean_map_comp,pairMean_map_comp,Function.comp_def]

theorem localFloor_map (p : FiniteLaw Ω) (f : Ω → A) (x : A → ℝ) :
    localFloor (p.map f) x = localFloor p (x ∘ f) := by
  simp only [localFloor,mean_map_comp,pairMean_map_comp,Function.comp_def]

end FiniteLaw

/-- Assembly of the finite rank planes with the three certified pointwise
response bounds and the low-entropy estimate. -/
def paperComparisons (hplanes : MeanPlaneBounds)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Numerics.CalibratedAt x y)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      amplitude x*amplitude y ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y) :
    MainComparisons (@localFloor) (@FiniteLaw.residualMean) baselineMean
      (273024/10^5) (3917801/10^6) (17/100) (baselineMean-1636/10^6) (63/100000)
      amplitude earlyPotential latePotential earlySlope where
  q_nonneg := by change 0 ≤ gainWeight; linarith [gainWeight_pos]
  lam_nonneg := by norm_num
  mu_nonneg := by norm_num
  tail_positive := by norm_num
  potential _ hx x _ := potential_certificate hx x
  amplitudeResponse := arcResponse
  amplitude_admissible := arc_admissible
  amplitude_minorant := ha
  global_response := by
    intro Ω _ p X
    refine ⟨p.mainResponse X,p.mainResponse_admissible X,?_⟩
    intro i
    split_ifs with h
    · have hf : p.mainResponse X i=calibratedResponse := if_pos h
      have H := (p.calibrated_gains X i (p.mainResponse X) (p.mainResponse_admissible X) hf hc).2
      rw [residualMean_map] at H
      exact H
    · have H := p.core_response_gain X i (le_of_not_gt h) hc ha
      rw [localFloor_map] at H
      exact H
  rank_nodes := by
    intro Ω _ p x hx he hs r
    rw [rankNode_eq]
    exact rank_law_at_node p x hx he hs r (hplanes r)
  tail := by
    intro Ω Y _ _ p x hx he hs early
    have H := low_entropy_margin p x early (p.residualMean x) hx he.le hs le_rfl
    have hsq := (p.map early).mean_nonneg (fun y => sq_nonneg ((p.conditionOr early y).mean (fun a => amplitude (x a))))
    unfold analysisBase analysisCut
    dsimp only [Function.comp_def] at H
    linarith only [H,hsq]

end
end Frankl
