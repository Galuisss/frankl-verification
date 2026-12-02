import Frankl.BudgetFixedTrace
import Frankl.BudgetFrequency

/-! The fixed-trace projection entropy inequality. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

namespace FiniteLaw
variable {Ω Y : Type*} [Fintype Ω] [Fintype Y] [Nonempty Ω]

theorem uniform_map_support (r : FiniteLaw Ω) (trace : Ω → Y) (v : Y)
    (hv : (r.map trace).mass v ≠ 0) : ((uniform Ω).map trace).mass v ≠ 0 := by
  obtain ⟨ω,hω⟩ := r.exists_preimage_of_map_mass_ne_zero trace v hv
  intro hzero
  have hz := (uniform Ω).mass_eq_zero_of_map_mass_zero trace v hzero ω hω
  change (Fintype.card Ω : ℝ)⁻¹ = 0 at hz
  exact (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)) hz

theorem uniform_expected_log_fibre (trace : Ω → Y) (R : FiniteLaw Y)
    (hsupport : ∀ v, R.mass v ≠ 0 → ((uniform Ω).map trace).mass v ≠ 0) :
    (∑ v, R.mass v*Real.log (Nat.card {ω // trace ω = v})) =
      Real.log (Nat.card Ω)-((uniform Ω).map trace).entropy-traceGain ((uniform Ω).map trace) R := by
  classical
  let P := (uniform Ω).map trace
  have hN : (Nat.card Ω : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  have hmass (v : Y) : P.mass v = (Nat.card {ω // trace ω = v} : ℝ)/(Nat.card Ω : ℝ) := by
    have h := uniform_map_mass trace v
    simpa only [← Nat.card_eq_fintype_card] using h
  have hpoint (v : Y) : R.mass v*Real.log (Nat.card {ω // trace ω = v}) =
      R.mass v*(Real.log (Nat.card Ω)+Real.log (P.mass v)) := by
    by_cases hv : R.mass v = 0
    · simp only [hv,zero_mul]
    · have hp := hsupport v hv
      have hM : (Nat.card {ω // trace ω = v} : ℝ) ≠ 0 := by
        intro hz
        have h := hmass v
        rw [hz,zero_div] at h
        exact hp h
      have hlog : Real.log (Nat.card {ω // trace ω = v}) = Real.log (Nat.card Ω)+Real.log (P.mass v) := by
        rw [hmass v,Real.log_div hM hN]
        ring
      rw [hlog]
  simp_rw [hpoint,mul_add]
  rw [sum_add_distrib,← sum_mul,R.total,one_mul]
  unfold entropy traceGain
  simp only [sub_mul,sum_sub_distrib,Real.negMulLog,neg_mul,sum_neg_distrib]
  ring

end FiniteLaw

theorem admissibleResponse_zero : AdmissibleResponse (fun _ => 0) := by
  intro x hx
  exact ⟨le_refl _,le_min hx.1 (sub_nonneg.mpr hx.2)⟩

variable {α : Type*} [DecidableEq α]

theorem independent_trace_completion_budget {F : Family α} (hF : UnionClosed F)
    (p : FiniteLaw F) (coord : ℕ → α) {k n : ℕ} (hkn : k ≤ n) :
    let X := fun (A : F) i => decide (coord i ∉ A.1)
    let P := p.map (bitPrefix X k)
    let R := (P.prod P).map FiniteLaw.andWord
    (∑ i ∈ Ico k n, p.independentLocalEntropy X i) ≤
      ∑ v : BitWord k,R.mass v*Real.log (Fintype.card {A : F // bitPrefix X k A = v}) := by
  let X := fun (A : F) i => decide (coord i ∉ A.1)
  let f : ℕ → ℝ → ℝ := fun _ _ => 0
  have hf : ∀ i, AdmissibleResponse (f i) := fun _ => admissibleResponse_zero
  have h := shared_independent_trace_completion_budget hF p coord f hf hkn (fun _ _ => rfl)
  dsimp only at h
  have he (i : ℕ) : p.sharedLocalEntropy X f hf i = p.independentLocalEntropy X i :=
    p.sharedLocalEntropy_zero_at X f hf i (fun _ _ => rfl)
  calc
    _ = ∑ i ∈ Ico k n,p.sharedLocalEntropy X f hf i := by
      apply sum_congr rfl
      intro i _
      exact (he i).symm
    _ ≤ _ := h

/-- The entropy half of the fixed-trace proposition. The sole local analytic
input is nonnegative gain for the response used after the independent trace. -/
theorem fixed_trace_entropy_bound {F : Family α} (hF : UnionClosed F) (hne : F.Nonempty)
    (coord : ℕ → α) {k n : ℕ} (hkn : k ≤ n)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (hzero : ∀ i < k, f i = fun _ => 0) (m : ℝ) (hm : 0 ≤ 2*m-1) :
    letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform F
    let X := fun (A : F) i => decide (coord i ∉ A.1)
    let P := p.map (bitPrefix X k)
    let R := (P.prod P).map FiniteLaw.andWord
    (∀ i ∈ Ico k n, 0 ≤ p.independentLocalEntropy X i + (2*m-1)*p.sharedLocalEntropy X f hf i -
      2*p.bitMean X i*p.localEntropy X i) →
    m*FiniteLaw.traceGain P R ≤ (maxFrequency F-(1-m))*(Real.log F.card-P.entropy) := by
  classical
  letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform F
  let X := fun (A : F) i => decide (coord i ∉ A.1)
  let P := p.map (bitPrefix X k)
  let R := (P.prod P).map FiniteLaw.andWord
  dsimp only
  intro hgain
  let T := ∑ v : BitWord k,R.mass v*Real.log (Nat.card {A : F // bitPrefix X k A = v})
  have hU : (∑ i ∈ Ico k n,p.independentLocalEntropy X i) ≤ T := by
    have h := independent_trace_completion_budget hF p coord hkn
    simpa only [← Nat.card_eq_fintype_card] using h
  have hV : (∑ i ∈ Ico k n,p.sharedLocalEntropy X f hf i) ≤ T := by
    have h := shared_independent_trace_completion_budget hF p coord f hf hkn hzero
    simpa only [← Nat.card_eq_fintype_card] using h
  obtain ⟨r,hr⟩ := unionPrefixLaw_lift hF p coord f hf k
  rw [p.unionPrefixLaw_zero_before X f hf k hzero] at hr
  have hsupp (v : BitWord k) (hv : R.mass v ≠ 0) : P.mass v ≠ 0 := by
    apply r.uniform_map_support (bitPrefix X k) v
    rwa [hr]
  have hT : T = Real.log F.card-P.entropy-FiniteLaw.traceGain P R := by
    have h := FiniteLaw.uniform_expected_log_fibre (bitPrefix X k) R hsupp
    have hN : Nat.card F = F.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    rw [hN] at h
    exact h
  have he : (∑ i ∈ Ico k n,p.localEntropy X i) = Real.log F.card-P.entropy := by
    rw [p.localEntropy_truncated X hkn]
    have hfull : (p.map (bitPrefix X n)).entropy = Real.log F.card := by
      rw [p.entropy_bit_chain]
      exact uniform_family_entropy_chain F hne coord n hcoverage
    rw [hfull]
  have hs (i : ℕ) : 1-maxFrequency F ≤ p.bitMean X i := by
    have hp := uniform_absence_probability F hne (coord i)
    have hmarg : frequency F (coord i) ≤ maxFrequency F := by
      by_cases hi : coord i ∈ support F
      · exact frequency_le_maxFrequency hi
      · simpa only [frequency,count_eq_zero_of_not_mem hi,Nat.cast_zero,zero_div] using maxFrequency_nonneg F
    change p.bitMean X i = 1-frequency F (coord i) at hp
    linarith
  have hlow : 2*(1-maxFrequency F)*(∑ i ∈ Ico k n,p.localEntropy X i) ≤
      (∑ i ∈ Ico k n,p.independentLocalEntropy X i) +
        (2*m-1)*(∑ i ∈ Ico k n,p.sharedLocalEntropy X f hf i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h := hgain i hi
    have hp := mul_nonneg (sub_nonneg.mpr (hs i)) (p.conditionalEntropyOf_nonneg (fun A => X A i) (bitPrefix X i))
    change 0 ≤ (p.bitMean X i-(1-maxFrequency F))*p.localEntropy X i at hp
    nlinarith
  have hv := mul_le_mul_of_nonneg_left hV hm
  rw [he] at hlow
  rw [hT] at hU hv
  nlinarith

end Frankl
