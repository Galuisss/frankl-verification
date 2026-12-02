import Frankl.BudgetConclusion
import Frankl.ProtocolGains

/-! Analytic inputs for the final real-family entropy argument. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

abbrev GainFunctional := ∀ {Ω : Type} [Fintype Ω], FiniteLaw Ω → (Ω → ℝ) → ℝ

def analysisBase (G : GainFunctional) {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) (x : Ω → ℝ)
    (m lam mu : ℝ) : ℝ :=
  lam*(pairMean p (fun a b => Real.binEntropy (x a*x b))-p.mean (fun a => Real.binEntropy (x a))) +
    mu*G p x-2*mu*(m-p.mean x)*p.mean (fun a => Real.binEntropy (x a))

def analysisRank (G : GainFunctional) {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) (x : Ω → ℝ)
    (m lam mu : ℝ) (B E N : ℝ → ℝ) (w : ℝ) : ℝ :=
  analysisBase G p x m lam mu + w*p.mean (fun a => E (x a)) +
    (1-w)*p.mean (fun a => N (x a)) + (1-w)/2*(p.mean (fun a => B (x a)))^2

def analysisCut {Ω Y : Type} [Fintype Ω] [Fintype Y]
    (p : FiniteLaw Ω) (x : Ω → ℝ) (early : Ω → Y) (m : ℝ) (B : ℝ → ℝ) : ℝ :=
  p.mean (fun a => ((p.conditionOr early (early a)).mean x-m)*Real.binEntropy (x a)) +
    (p.map early).mean (fun y => ((p.conditionOr early y).mean (fun a => B (x a)))^2)/2

/-- These inputs are finite-law analytic inequalities. All family counting,
protocol construction, conditioning, pruning and random-order arguments are
provided by the downstream theorem. -/
structure MainComparisons (Gcore Gtail : GainFunctional) (m lam mu z s₀ c : ℝ)
    (B E N K : ℝ → ℝ) where
  q_nonneg : 0 ≤ 2*m-1
  lam_nonneg : 0 ≤ lam
  mu_nonneg : 0 ≤ mu
  tail_positive : 0 < c
  potential : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    E a+N x+K a*(x-a) ≤ (a-m)*Real.binEntropy x
  amplitudeResponse : ℝ → ℝ
  amplitude_admissible : AdmissibleResponse amplitudeResponse
  amplitude_minorant : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    B x*B y ≤ (2*m-1)*Real.binEntropy (x*y+amplitudeResponse x*amplitudeResponse y)-deficit x y
  global_response : ∀ {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℕ → Bool),
    ∃ (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)), ∀ i,
      if p.localEntropy X i < z then
        Gtail p (p.posteriorValue X i) ≤ p.localGain X f hf m i
      else Gcore p (p.posteriorValue X i) ≤ p.localGain X f hf m i
  rank_nodes : ∀ {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) (x : Ω → ℝ)
    (hx : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1)
    (he : z ≤ p.mean (fun a => Real.binEntropy (x a)))
    (hs : s₀-1/10^9 ≤ p.mean x) (j : Fin 25),
      rankNode j-134/10^9 ≤ analysisRank Gcore p x m lam mu B E N ((j : ℝ)/24)
  tail : ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] (p : FiniteLaw Ω) (x : Ω → ℝ)
    (hx : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1)
    (he : p.mean (fun a => Real.binEntropy (x a)) < z)
    (hs : s₀-1/10^9 ≤ p.mean x) (early : Ω → Y),
      c*p.mean (fun a => Real.binEntropy (x a)) ≤
        analysisBase Gtail p x m lam mu+analysisCut p x early m B

namespace FiniteLaw
variable {Ω Y : Type} [Fintype Ω] [Fintype Y]

theorem mean_map (p : FiniteLaw Ω) (f : Ω → Y) (g : Y → ℝ) :
    (p.map f).mean g = p.mean (g ∘ f) := p.sum_map f g

theorem pairMean_map (p : FiniteLaw Ω) (f : Ω → Y) (g : Y → Y → ℝ) :
    pairMean (p.map f) g = pairMean p (fun a b => g (f a) (f b)) := by
  unfold pairMean
  rw [mean_map]
  congr 1
  funext a
  exact p.mean_map f (g (f a))

theorem independent_as_row_pair (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) :
    p.independentLocalEntropy X i = pairMean p
      (fun a b => Real.binEntropy (p.posteriorValue X i a*p.posteriorValue X i b)) := by
  rw [independent_as_pair,pairMean_map]
  rfl

theorem globalCoordinateBudget_ge_analysis (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ)
    (G : GainFunctional) (m lam mu : ℝ) (hmu : 0 ≤ mu)
    (hg : G p (p.posteriorValue X i) ≤ p.localGain X f hf m i) :
    analysisBase G p (p.posteriorValue X i) m lam mu ≤ p.globalCoordinateBudget X f hf m lam mu i := by
  unfold analysisBase globalCoordinateBudget
  rw [← independent_as_row_pair,← localEntropy_eq_mean,posteriorValue_mean]
  have h := mul_le_mul_of_nonneg_left hg hmu
  linarith

end FiniteLaw

theorem analysisRank_concave (G : GainFunctional) {Ω : Type} [Fintype Ω]
    (p : FiniteLaw Ω) (x : Ω → ℝ) (m lam mu : ℝ) (B E N : ℝ → ℝ) :
    ConcaveOn ℝ (Set.Icc 0 1) (analysisRank G p x m lam mu B E N) := by
  refine ⟨convex_Icc ..,?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul,analysisRank]
  rw [show b = 1-a by linarith]
  exact le_of_eq (by ring)

end Frankl
