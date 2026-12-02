import Frankl.BudgetProjection
import Frankl.BaselineBound

/-! The fixed-trace entropy proposition with the verified baseline response. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

def independentPrefixResponse (k : ℕ) (response : ℝ → ℝ) (i : ℕ) : ℝ → ℝ :=
  if i < k then (fun _ => 0) else response

theorem independentPrefixResponse_admissible (k : ℕ) (response : ℝ → ℝ)
    (hresponse : AdmissibleResponse response) (i : ℕ) :
    AdmissibleResponse (independentPrefixResponse k response i) := by
  unfold independentPrefixResponse
  split_ifs
  · exact admissibleResponse_zero
  · exact hresponse

variable {α : Type*} [DecidableEq α]

/-- Proposition (fixed), for a coordinate encoding of the prescribed trace. -/
theorem baseline_fixed_trace_bound {F : Family α} (hF : UnionClosed F) (hne : F.Nonempty)
    (coord : ℕ → α) {k n : ℕ} (hkn : k ≤ n)
    (hcoverage : ∀ i ∈ support F, ∃ j : Fin n, coord j = i) :
    letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform F
    let X := fun (A : F) i => decide (coord i ∉ A.1)
    let P := p.map (bitPrefix X k)
    let R := (P.prod P).map FiniteLaw.andWord
    baselineMean*FiniteLaw.traceGain P R ≤
      (maxFrequency F-cStar)*(Real.log F.card-P.entropy) := by
  letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform F
  let X := fun (A : F) i => decide (coord i ∉ A.1)
  let f := independentPrefixResponse k baseResponse
  let hf := fun i => independentPrefixResponse_admissible k baseResponse base_admissible i
  have hzero : ∀ i < k, f i = fun _ => 0 := by
    intro i hi
    simp only [f,independentPrefixResponse,ite_eq_left hi]
  have hq : 0 ≤ 2*baselineMean-1 := by
    change 0 ≤ gainWeight
    exact gainWeight_pos.trans' (by norm_num : (0 : ℝ) ≤ 23/100)
  have h := fixed_trace_entropy_bound hF hne coord hkn hcoverage f hf hzero baselineMean hq
  have hgain (i : ℕ) (hi : i ∈ Ico k n) :
      0 ≤ p.independentLocalEntropy X i+(2*baselineMean-1)*p.sharedLocalEntropy X f hf i-
        2*p.bitMean X i*p.localEntropy X i := by
    have hfi : f i = baseResponse := by
      simp only [f,independentPrefixResponse,ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)]
    exact baseline_local_gain p X f hf i hfi
  have hb := h hgain
  have he : 1-baselineMean = cStar := by unfold baselineMean; ring
  rw [he] at hb
  exact hb

end Frankl
