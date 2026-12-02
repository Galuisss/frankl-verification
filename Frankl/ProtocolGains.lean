import Frankl.BudgetFibre
import Frankl.LocalGains
import Frankl.TableResponse

namespace Frankl.FiniteLaw
open Finset
variable {Ω : Type*} [Fintype Ω]

theorem independent_as_pair (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) :
    p.independentLocalEntropy X i = pairMean (p.map (bitPrefix X i))
      (fun a b => Real.binEntropy (p.bitPosterior X i a * p.bitPosterior X i b)) := by
  simp only [independentLocalEntropy, pairMean, mean, mul_sum, mul_assoc]

theorem shared_as_pairs (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    p.sharedLocalEntropy X f hf i = (signPrefixLaw i).mean fun z =>
      pairMean (p.responsePrefixLaw X f hf i z) fun a b =>
        Real.binEntropy (p.bitPosterior X i a * p.bitPosterior X i b +
          f i (p.bitPosterior X i a) * f i (p.bitPosterior X i b)) := by
  simp only [sharedLocalEntropy_eq, pairMean, mean, mul_sum, mul_assoc]

theorem posterior_entropy_mean (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) :
    (p.map (bitPrefix X i)).mean (fun a => Real.binEntropy (p.bitPosterior X i a)) =
    p.localEntropy X i := by
  exact (conditionalEntropyOf_bool ..).symm

/-- Any pointwise gain transfers to the actual sequential protocol at this
coordinate, independently of the responses used on all earlier coordinates. -/
theorem protocol_transfer (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) (B : ℝ → ℝ) (q : ℝ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      B x * B y ≤ q*Real.binEntropy (x*y+f i x*f i y) - deficit x y) :
    ((p.map (bitPrefix X i)).mean (fun a => B (p.bitPosterior X i a)))^2 ≤
      p.independentLocalEntropy X i + q*p.sharedLocalEntropy X f hf i -
        2*p.bitMean X i*p.localEntropy X i := by
  let P := p.responsePrefixLaw X f hf i
  let x := p.bitPosterior X i
  have H := transfer_minorant (signPrefixLaw i) P x (p.bitPosterior_mem X i)
    q (fun a => B (x a)) (fun a b => Real.binEntropy (x a*x b + f i (x a)*f i (x b)))
    (fun a b => h _ (p.bitPosterior_mem X i a) _ (p.bitPosterior_mem X i b))
  dsimp only [P,x] at H
  rw [responsePrefixLaw_marginal, ←independent_as_pair, ←shared_as_pairs,
    posterior_entropy_mean] at H
  simpa only [mean,bitPosterior,posterior_mean,bitMean] using H

/-- The interpolated table's amplitude survives the past shared signs. -/
theorem table_protocol_gain (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) (hf' : f i = tableResponse) :
    Real.log 2 * ((p.map (bitPrefix X i)).mean (fun a => tableAmplitude (p.bitPosterior X i a)))^2 ≤
      p.sharedLocalEntropy X f hf i := by
  let x := p.bitPosterior X i
  have hnode (a b : BitWord i) : Real.log 2*tableAmplitude (x a)*tableAmplitude (x b) ≤
      Real.binEntropy (x a*x b + f i (x a)*f i (x b)) := by
    rw [hf']
    exact tableResponse_minorant (p.bitPosterior_mem X i a) (p.bitPosterior_mem X i b)
  have H := product_amplitude (signPrefixLaw i) (p.responsePrefixLaw X f hf i)
    (fun a => tableAmplitude (x a)) (Real.log 2) (Real.log_pos (by norm_num)).le
    (fun a b => Real.binEntropy (x a*x b + f i (x a)*f i (x b)))
    hnode
  dsimp only [x] at H
  rwa [responsePrefixLaw_marginal, ←shared_as_pairs] at H

end Frankl.FiniteLaw
