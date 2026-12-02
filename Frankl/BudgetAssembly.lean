import Frankl.PrefixPosterior
import Frankl.TwoObservations
import Frankl.RandomOrder
import Frankl.RankAssembly

/-! Actual trace-fibre budgets in the martingale form used by rank estimates. -/

noncomputable section
namespace Frankl

open scoped BigOperators
open Finset

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]

theorem independentLocalEntropy_nonneg (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) :
    0 ≤ p.independentLocalEntropy X i := by
  unfold independentLocalEntropy
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  apply mul_nonneg (mul_nonneg ((p.map (bitPrefix X i)).nonneg a)
    ((p.map (bitPrefix X i)).nonneg b))
  apply Real.binEntropy_nonneg
  · exact mul_nonneg (p.bitPosterior_mem X i a).1 (p.bitPosterior_mem X i b).1
  · nlinarith [(p.bitPosterior_mem X i a).1,(p.bitPosterior_mem X i a).2,
      (p.bitPosterior_mem X i b).1,(p.bitPosterior_mem X i b).2]

theorem sharedLocalEntropy_nonneg (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    0 ≤ p.sharedLocalEntropy X f hf i := by
  unfold sharedLocalEntropy
  apply sum_nonneg
  intro z _
  apply mul_nonneg ((p.taggedPrefixLaw X f hf i).nonneg z)
  rw [← sharedSignLaw_union_entropy (f i) (hf i) _ _
    (p.bitPosterior_mem X i z.2.1) (p.bitPosterior_mem X i z.2.2)]
  exact entropy_nonneg _

def localGain (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (m : ℝ) (i : ℕ) : ℝ :=
  p.independentLocalEntropy X i + (2*m-1)*p.sharedLocalEntropy X f hf i -
    2*p.bitMean X i*p.localEntropy X i

def cutContribution (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ)
    (m : ℝ) (k i : ℕ) : ℝ :=
  p.mean (fun ω =>
    (((p.conditionOr (bitPrefix X k) (bitPrefix X k ω)).mean (p.posteriorValue X i))-m) *
      Real.binEntropy (p.posteriorValue X i ω)) +
  (p.map (bitPrefix X k)).mean (fun v =>
    ((p.conditionOr (bitPrefix X k) v).mean (fun ω => B (p.posteriorValue X i ω)))^2) / 2

def globalProtocolBudget (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (m lam mu : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, (lam*(p.independentLocalEntropy X i-p.localEntropy X i) +
    mu*p.localGain X f hf m i - 2*mu*(m-p.bitMean X i)*p.localEntropy X i)

end FiniteLaw

variable {α : Type*} [DecidableEq α]

theorem actual_global_protocol_budget {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (coord : ℕ → α) (n : ℕ)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (m lam mu : ℝ) (hm : 0 ≤ 2*m-1) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    (FiniteLaw.uniform {A // A ∈ F}).globalProtocolBudget
      (fun A => rowBits coord A.1) f hf m lam mu n ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
  have he : (∑ i ∈ range n, p.localEntropy X i) = Real.log F.card :=
    uniform_family_entropy_chain F hne coord n hcoverage
  have hU : (∑ i ∈ range n, p.independentLocalEntropy X i) ≤ Real.log F.card :=
    independent_union_entropy_budget hF p coord n
  have hV := shared_sign_union_entropy_budget hF p coord f hf n
  have hfin (g : ℕ → ℝ) : (∑ i : Fin n, g i) = ∑ i ∈ range n, g i := by
    rw [sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    rw [dite_eq_left (mem_range.mp hi)]
  apply global_budget_algebra
    (U := fun i : Fin n => p.independentLocalEntropy X i)
    (V := fun i : Fin n => p.sharedLocalEntropy X f hf i)
    (e := fun i : Fin n => p.localEntropy X i)
    (s := fun i : Fin n => p.bitMean X i) m lam mu hlam hmu hm
  · rw [hfin,hfin,he]
    exact hU
  · rw [hfin,hfin,he]
    exact hV

/-- In one actual nonempty fibre the late mean, entropy and amplitude are the
conditional moments of the original late posterior. -/
theorem actual_fibre_remaining_amplitude {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (coord : ℕ → α) (n k : ℕ) (v : BitWord k)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (B : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ 2*m-1) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
    let Y := bitPrefix X k
    let r := p.conditionOr Y v
    (p.map Y).mass v ≠ 0 →
    (∀ i : Fin n, k ≤ i →
      ((r.mean (fun ω => B (r.posteriorValue X i ω)))^2 ≤ r.localGain X f hf m i)) →
    (∑ i : Fin n, if k ≤ i then
      (r.mean (p.posteriorValue X i)-m)*
        r.mean (fun ω => Real.binEntropy (p.posteriorValue X i ω)) +
      (r.mean (fun ω => B (p.posteriorValue X i ω)))^2/2 else 0) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
  let Y := bitPrefix X k
  let r := p.conditionOr Y v
  dsimp only
  intro hv hgain
  have hbudget := conditioned_fibre_budget hF hne coord n k v hcoverage f hf m hm hv
  apply le_trans _ hbudget
  apply sum_le_sum
  intro i _
  by_cases hki : k ≤ i
  · rw [ite_eq_left hki]
    have hg := hgain i hki
    rw [p.posterior_moment_condition_prefix X hki v hv B] at hg
    have ha := p.bitMean_condition_prefix X hki v hv
    have he := p.localEntropy_condition_prefix X hki v hv
    change (r.mean (p.posteriorValue X i)-m)*
        r.mean (fun ω => Real.binEntropy (p.posteriorValue X i ω)) +
        (r.mean (fun ω => B (p.posteriorValue X i ω)))^2/2 ≤
      (r.bitMean X i-m)*r.localEntropy X i + r.localGain X f hf m i/2
    rw [← ha,← he]
    linarith
  · rw [ite_eq_right hki]
    have he := p.localEntropy_condition_early X (lt_of_not_ge hki) v hv
    change 0 ≤ (r.bitMean X i-m)*r.localEntropy X i + r.localGain X f hf m i/2
    change r.localEntropy X i = 0 at he
    rw [he]
    unfold FiniteLaw.localGain
    rw [he]
    have hU := r.independentLocalEntropy_nonneg X i
    have hV := mul_nonneg hm (r.sharedLocalEntropy_nonneg X f hf i)
    linarith

/-- Equation (fcontrib) on an actual family, with the two conditional moments
written on its original row space. Only the local gain estimate is external. -/
theorem actual_cut_amplitude_budget {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (coord : ℕ → α) (n k : ℕ)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : BitWord k → ℕ → ℝ → ℝ) (hf : ∀ v i, AdmissibleResponse (f v i))
    (B : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ 2*m-1) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
    let Y := bitPrefix X k
    (∀ v, (p.map Y).mass v ≠ 0 → ∀ i : Fin n, k ≤ i →
      ((p.conditionOr Y v).mean (fun ω => B ((p.conditionOr Y v).posteriorValue X i ω)))^2 ≤
        (p.conditionOr Y v).localGain X (f v) (hf v) m i) →
    (∑ i : Fin n, if k ≤ i then p.cutContribution X B m k i else 0) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let X := fun (A : {A // A ∈ F}) => rowBits coord A.1
  let Y := bitPrefix X k
  dsimp only
  intro hgain
  have h : (∑ v, (p.map Y).mass v *
      ∑ i : Fin n, if k ≤ i then
        ((p.conditionOr Y v).mean (p.posteriorValue X i)-m)*
          (p.conditionOr Y v).mean (fun ω => Real.binEntropy (p.posteriorValue X i ω)) +
        ((p.conditionOr Y v).mean (fun ω => B (p.posteriorValue X i ω)))^2/2 else 0) ≤ 0 := by
    apply sum_nonpos
    intro v _
    by_cases hv : (p.map Y).mass v = 0
    · simp only [hv,zero_mul,le_refl]
    · apply mul_nonpos_of_nonneg_of_nonpos ((p.map Y).nonneg v)
      exact actual_fibre_remaining_amplitude hF hne coord n k v hcoverage
        (f v) (hf v) B m hm hv (hgain v hv)
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  have he (i : Fin n) :
      (∑ v, (p.map Y).mass v * (if k ≤ i then
        ((p.conditionOr Y v).mean (p.posteriorValue X i)-m)*
          (p.conditionOr Y v).mean (fun ω => Real.binEntropy (p.posteriorValue X i ω)) +
        ((p.conditionOr Y v).mean (fun ω => B (p.posteriorValue X i ω)))^2/2 else 0)) =
      if k ≤ i then p.cutContribution X B m k i else 0 := by
    by_cases hki : k ≤ i
    · simp only [ite_eq_left hki,mul_add,sum_add_distrib]
      unfold FiniteLaw.cutContribution
      congr 1
      · exact p.mean_cond_mul Y
          (fun v => (p.conditionOr Y v).mean (p.posteriorValue X i)-m)
          (fun ω => Real.binEntropy (p.posteriorValue X i ω))
      · simp only [FiniteLaw.mean,← mul_div_assoc,← sum_div]
        rfl
    · simp only [ite_eq_right hki,mul_zero,sum_const_zero]
  simp_rw [he] at h
  exact h

namespace FiniteLaw

/-- The potential interpolation and conditional-amplitude square lower-bound
the actual cut contribution used in random-order accounting. -/
theorem cutContribution_potential_lower {Ω ι : Type*} [Fintype Ω]
    (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ) (m : ℝ) (k i : ℕ)
    (a F slope : ι → ℝ) (N : ℝ → ℝ)
    (left right : BitWord k → ι) (v : BitWord k → ℝ)
    (hv : ∀ y, v y ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ y, (p.conditionOr (bitPrefix X k) y).mean (p.posteriorValue X i) =
      (1-v y)*a (left y) + v y*a (right y))
    (hN : ∀ j ω, F j + slope j*(p.posteriorValue X i ω-a j) + N (p.posteriorValue X i ω) ≤
      (a j-m)*Real.binEntropy (p.posteriorValue X i ω)) :
    (p.map (bitPrefix X k)).mean (fun y =>
      earlyValue (v y) (a (left y)) (a (right y))
        (F (left y)) (F (right y)) (slope (left y)) (slope (right y))) +
    p.mean (fun ω => N (p.posteriorValue X i ω)) +
    (p.mean (fun ω => B (p.posteriorValue X i ω)))^2/2 ≤ p.cutContribution X B m k i := by
  have hp := two_observations p (bitPrefix X k) (p.posteriorValue X i)
    (fun ω => Real.binEntropy (p.posteriorValue X i ω))
    (fun ω => N (p.posteriorValue X i ω)) m a F slope left right v hv hmean hN
  have hs := (p.map (bitPrefix X k)).sq_mean_le_mean_sq
    (fun y => (p.conditionOr (bitPrefix X k) y).mean (fun ω => B (p.posteriorValue X i ω)))
  rw [mean_condition] at hs
  unfold cutContribution
  linarith

end FiniteLaw

end Frankl
