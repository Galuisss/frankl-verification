import Frankl.ProtocolGains
import Frankl.RankLaw
import Frankl.BudgetConclusion
import Frankl.CalibratedBoxes

namespace Frankl
open FiniteLaw Real Set
noncomputable section

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]

def residualMean (p : FiniteLaw Ω) (X : Ω → ℝ) :=
  baselineQ*(p.mean (phi ∘ X))^2 - pairMean p (fun a b => deficit (X a) (X b))
def calFloor (p : FiniteLaw Ω) (X : Ω → ℝ) :=
  p.residualMean X + baselineQ*(2*p.mean (phi ∘ X)*p.mean (improvement ∘ X)-
    p.mean (fun i => improvement (X i)^2))
def tabFloor (p : FiniteLaw Ω) (X : Ω → ℝ) :=
  p.residualMean X + baselineQ*((p.mean (tableAmplitude ∘ X))^2-(p.mean (phi ∘ X))^2)
def arcFloor (p : FiniteLaw Ω) (X : Ω → ℝ) := (p.mean (amplitude ∘ X))^2

def selectedResponse (p : FiniteLaw Ω) (X : Ω → ℝ) : ℝ → ℝ :=
  if p.tabFloor X ≤ p.calFloor X ∧ p.arcFloor X ≤ p.calFloor X then calibratedResponse
  else if p.arcFloor X ≤ p.tabFloor X then tableResponse else arcResponse

theorem selected_admissible (p : FiniteLaw Ω) (X : Ω → ℝ) : AdmissibleResponse (p.selectedResponse X) := by
  unfold selectedResponse
  split_ifs <;> first | exact calibrated_admissible | exact tableResponse_admissible | exact arc_admissible

def mainResponse (p : FiniteLaw Ω) (bits : Ω → ℕ → Bool) (i : ℕ) : ℝ → ℝ :=
  if p.localEntropy bits i < 17/100 then calibratedResponse
  else (p.map (bitPrefix bits i)).selectedResponse (p.bitPosterior bits i)

theorem mainResponse_admissible (p : FiniteLaw Ω) (bits : Ω → ℕ → Bool) (i : ℕ) :
    AdmissibleResponse (p.mainResponse bits i) := by
  unfold mainResponse; split
  · exact calibrated_admissible
  · exact selected_admissible (p.map (bitPrefix bits i)) (p.bitPosterior bits i) 

private theorem actual_loss (p : FiniteLaw Ω) (bits : Ω → ℕ → Bool) (i : ℕ) :
    (pairMean (p.map (bitPrefix bits i)) fun a b => deficit (p.bitPosterior bits i a) (p.bitPosterior bits i b)) =
      2*p.bitMean bits i*p.localEntropy bits i-p.independentLocalEntropy bits i := by
  rw [deficit_as_cost, ←independent_as_pair,posterior_entropy_mean]
  have h : (p.map (bitPrefix bits i)).mean (p.bitPosterior bits i) = p.bitMean bits i := p.posterior_mean _ _
  rw [h]

private theorem product_bound (p : FiniteLaw Ω) (bits : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) (T : ℝ → ℝ)
    (hT : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      log 2*T x*T y ≤ binEntropy (x*y+f i x*f i y)) :
    log 2*((p.map (bitPrefix bits i)).mean (T ∘ p.bitPosterior bits i))^2 ≤ p.sharedLocalEntropy bits f hf i := by
  let x := p.bitPosterior bits i
  have H := product_amplitude (signPrefixLaw i) (p.responsePrefixLaw bits f hf i)
    (T ∘ x) (log 2) (log_pos (by norm_num)).le
    (fun a b => binEntropy (x a*x b+f i (x a)*f i (x b))) (fun a b =>
      hT _ (p.bitPosterior_mem bits i a) _ (p.bitPosterior_mem bits i b))
  dsimp only [x] at H
  rwa [responsePrefixLaw_marginal, ←shared_as_pairs] at H

theorem calibrated_gains (p : FiniteLaw Ω) (bits : Ω → ℕ → Bool) (i : ℕ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (hfi : f i = calibratedResponse)
    (hcal : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Numerics.CalibratedAt x y) :
    let law := p.map (bitPrefix bits i)
    let X := p.bitPosterior bits i
    law.calFloor X ≤ p.localGain bits f hf baselineMean i ∧
    law.residualMean X ≤ p.localGain bits f hf baselineMean i := by
  dsimp only
  let x := p.bitPosterior bits i
  have hnode (a b : BitWord i) : log 2*(phi (x a)*phi (x b)+phi (x a)*improvement (x b)+
      improvement (x a)*phi (x b)) ≤ binEntropy (x a*x b+f i (x a)*f i (x b)) := by
    rw [hfi]; exact hcal _ (p.bitPosterior_mem bits i a) _ (p.bitPosterior_mem bits i b)
  have H := calibration_amplitude (signPrefixLaw i) (p.responsePrefixLaw bits f hf i) (phi ∘ x)
    (improvement ∘ x) (log 2) (log_pos (by norm_num)).le
    (fun a b => binEntropy (x a*x b+f i (x a)*f i (x b))) hnode
  dsimp only [x] at H
  rw [responsePrefixLaw_marginal, ←shared_as_pairs] at H
  have hc : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      log 2*phi u*phi v ≤ binEntropy (u*v+f i u*f i v) := by
    intro u hu v hv
    rw [hfi]
    apply le_trans _ (hcal _ hu _ hv)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (log_pos (by norm_num)).le
    linarith [mul_nonneg (phi_unit hu).1 (improvement_nonneg hv),mul_nonneg (improvement_nonneg hu) (phi_unit hv).1]
  have H' := p.product_bound bits f hf i phi hc
  have hq : 0 ≤ gainWeight := by linarith [gainWeight_pos]
  have h₁ := mul_le_mul_of_nonneg_left H hq
  have h₂ := mul_le_mul_of_nonneg_left H' hq
  unfold calFloor residualMean
  rw [actual_loss]
  change _ ≤ p.independentLocalEntropy bits i+gainWeight*p.sharedLocalEntropy bits f hf i-
    2*p.bitMean bits i*p.localEntropy bits i ∧ _ ≤ _
  rw [show baselineQ=gainWeight*log 2 from rfl]
  unfold localGain
  change _ ≤ _ ∧ _ ≤ p.independentLocalEntropy bits i+gainWeight*p.sharedLocalEntropy bits f hf i-
    2*p.bitMean bits i*p.localEntropy bits i
  dsimp only [Function.comp_apply] at h₁
  constructor <;> linarith only [h₁,h₂]

theorem core_response_gain (p : FiniteLaw Ω) (bits : Ω → ℕ → Bool) (i : ℕ) (he : 17/100 ≤ p.localEntropy bits i)
    (hcal : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Numerics.CalibratedAt x y)
    (harc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      amplitude x*amplitude y ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y) :
    localFloor (p.map (bitPrefix bits i)) (p.bitPosterior bits i) ≤
      p.localGain bits (p.mainResponse bits) (p.mainResponse_admissible bits) baselineMean i := by
  let P := p.map (bitPrefix bits i)
  let X := p.bitPosterior bits i
  let f := p.mainResponse bits
  let hf := p.mainResponse_admissible bits
  change max (max (P.calFloor X) (P.tabFloor X)) (P.arcFloor X) ≤ p.localGain bits f hf baselineMean i
  have heq : f i = P.selectedResponse X := if_neg (not_lt_of_ge he)
  by_cases hc : P.tabFloor X ≤ P.calFloor X ∧ P.arcFloor X ≤ P.calFloor X
  · have H := p.calibrated_gains bits i f hf (heq.trans (if_pos hc)) hcal
    simpa only [max_eq_left hc.1,max_eq_left hc.2] using H.1
  by_cases ht : P.arcFloor X ≤ P.tabFloor X
  · have hct : P.calFloor X ≤ P.tabFloor X := by by_contra! H; exact hc ⟨H.le,ht.trans H.le⟩
    have Hf : f i = tableResponse := by rw [heq,selectedResponse,if_neg hc,if_pos ht]
    have H := p.table_protocol_gain bits f hf i Hf
    have H' := mul_le_mul_of_nonneg_left H (by linarith [gainWeight_pos] : 0≤gainWeight)
    rw [max_eq_right hct,max_eq_left ht]
    unfold tabFloor residualMean
    dsimp only [P,X]
    rw [actual_loss]
    unfold localGain
    change _ ≤ _+gainWeight*_-_
    rw [show baselineQ=gainWeight*log 2 from rfl]
    change gainWeight*(log 2*((p.map (bitPrefix bits i)).mean (tableAmplitude ∘ p.bitPosterior bits i))^2) ≤ _ at H'
    linarith only [H']
  · have hta := le_of_not_ge ht
    have hca : P.calFloor X ≤ P.arcFloor X := by by_contra! H; exact hc ⟨hta.trans H.le,H.le⟩
    have Hf : f i=arcResponse := by rw [heq,selectedResponse,if_neg hc,if_neg ht]
    rw [max_eq_right (max_le hca hta)]
    exact p.protocol_transfer bits f hf i amplitude gainWeight (by
      intro u hu v hv; rw [Hf]; exact harc u hu v hv)

end FiniteLaw
end
end Frankl
