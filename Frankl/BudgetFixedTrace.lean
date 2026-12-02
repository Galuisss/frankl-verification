import Frankl.BudgetCompletion

/-! Entropy caps for unions sharing a prescribed initial trace law. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

def andWord {k : ℕ} (z : BitWord k × BitWord k) : BitWord k := fun j => z.1 j && z.2 j

theorem responsePrefixLaw_zero_before (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (k : ℕ)
    (hzero : ∀ i < k, f i = fun _ => 0) (signs : BitWord k) :
    p.responsePrefixLaw X f hf k signs = p.map (bitPrefix X k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hbefore : ∀ i < k, f i = fun _ => 0 := fun i hi => hzero i (by omega)
    have hk : f k = fun _ => 0 := hzero k (by omega)
    rw [responsePrefixLaw,ih hbefore]
    simp only [hk,responseProbability,add_zero,sub_zero,ite_self]
    exact (p.prefixLaw_succ X k).symm

theorem unionPrefixLaw_zero_before (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (k : ℕ)
    (hzero : ∀ i < k, f i = fun _ => 0) :
    p.unionPrefixLaw X f hf k =
      ((p.map (bitPrefix X k)).prod (p.map (bitPrefix X k))).map andWord := by
  let q := p.taggedPrefixLaw X f hf k
  have hm : q.map Prod.snd = (p.map (bitPrefix X k)).prod (p.map (bitPrefix X k)) := by
    change (p.taggedPrefixLaw X f hf k).map Prod.snd = _
    rw [taggedPrefixLaw,jointKernel_snd]
    simp_rw [p.responsePrefixLaw_zero_before X f hf k hzero]
    ext z
    change (∑ s, (signPrefixLaw k).mass s *
      ((p.map (bitPrefix X k)).prod (p.map (bitPrefix X k))).mass z) = _
    rw [← sum_mul,FiniteLaw.total,one_mul]
  change q.map unionWord = _
  have he : (unionWord : TaggedBitWord k → BitWord k) = andWord ∘ Prod.snd := rfl
  rw [he,← map_map,hm]

theorem sharedLocalEntropy_zero_at (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ)
    (hzero : ∀ j ≤ i, f j = fun _ => 0) :
    p.sharedLocalEntropy X f hf i = p.independentLocalEntropy X i := by
  rw [sharedLocalEntropy_eq]
  simp_rw [p.responsePrefixLaw_zero_before X f hf i (fun j hj => hzero j hj.le)]
  simp only [hzero i le_rfl,zero_mul,add_zero]
  change (∑ signs : BitWord i, (signPrefixLaw i).mass signs * p.independentLocalEntropy X i) = _
  rw [← sum_mul,FiniteLaw.total,one_mul]

end FiniteLaw

variable {α : Type*} [DecidableEq α]

theorem unionPrefixLaw_lift {F : Family α} (hF : UnionClosed F)
    (p : FiniteLaw F) (coord : ℕ → α)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (n : ℕ) :
    ∃ r : FiniteLaw F, r.map (bitPrefix (fun (A : F) i => decide (coord i ∉ A.1)) n) =
      p.unionPrefixLaw (fun (A : F) i => decide (coord i ∉ A.1)) f hf n := by
  let X := fun (A : F) i => decide (coord i ∉ A.1)
  let q := p.taggedPrefixLaw X f hf n
  haveI : Nonempty F := p.nonempty
  have hrange : ∀ z : TaggedBitWord n, q.mass z ≠ 0 → ∃ A : F, bitPrefix X n A = unionWord z := by
    intro z hz
    have hleft : (p.map (bitPrefix X n)).mass z.2.1 ≠ 0 := by
      intro hzero
      have hm : (q.map (fun z => z.2.1)).mass z.2.1 = 0 := by
        rw [FiniteLaw.taggedPrefixLaw_first]
        exact hzero
      exact hz (q.mass_eq_zero_of_map_mass_zero (fun z => z.2.1) z.2.1 hm z rfl)
    have hright : (p.map (bitPrefix X n)).mass z.2.2 ≠ 0 := by
      intro hzero
      have hm : (q.map (fun z => z.2.2)).mass z.2.2 = 0 := by
        rw [FiniteLaw.taggedPrefixLaw_second]
        exact hzero
      exact hz (q.mass_eq_zero_of_map_mass_zero (fun z => z.2.2) z.2.2 hm z rfl)
    obtain ⟨A,hA⟩ := p.exists_preimage_of_map_mass_ne_zero (bitPrefix X n) z.2.1 hleft
    obtain ⟨B,hB⟩ := p.exists_preimage_of_map_mass_ne_zero (bitPrefix X n) z.2.2 hright
    refine ⟨⟨A.1 ∪ B.1,hF A.2 B.2⟩,?_⟩
    funext j
    have ha := congrFun hA j
    have hb := congrFun hB j
    change decide (coord j ∉ A.1) = z.2.1 j at ha
    change decide (coord j ∉ B.1) = z.2.2 j at hb
    change decide (coord j ∉ A.1 ∪ B.1) = (z.2.1 j && z.2.2 j)
    rw [← ha,← hb]
    simp [Finset.mem_union,not_or]
  obtain ⟨r,hr⟩ := q.exists_law_map_of_range unionWord (bitPrefix X n) hrange
  exact ⟨r,hr⟩

theorem shared_completion_budget {F : Family α} (hF : UnionClosed F)
    (p : FiniteLaw F) (coord : ℕ → α)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) {k n : ℕ} (hkn : k ≤ n) :
    let X := fun (A : F) i => decide (coord i ∉ A.1)
    (∑ i ∈ Ico k n, p.sharedLocalEntropy X f hf i) ≤
      ∑ v : BitWord k, (p.unionPrefixLaw X f hf k).mass v *
        Real.log (Fintype.card {A : F // bitPrefix X k A = v}) := by
  classical
  let X := fun (A : F) i => decide (coord i ∉ A.1)
  obtain ⟨r,hr⟩ := unionPrefixLaw_lift hF p coord f hf n
  have hearly : r.map (bitPrefix X k) = p.unionPrefixLaw X f hf k := by
    rw [← wordTake_prefix X hkn,← FiniteLaw.map_map,hr,FiniteLaw.unionPrefixLaw_take]
  have hc := r.mapped_completion_entropy_bound (bitPrefix X n) (wordTake hkn)
  simp only [← Nat.card_eq_fintype_card] at hc ⊢
  change (r.map (bitPrefix X n)).entropy-(r.map (bitPrefix X k)).entropy ≤
    ∑ v : BitWord k,(r.map (bitPrefix X k)).mass v*
      Real.log (Nat.card {A : F // bitPrefix X k A = v}) at hc
  rw [hr,hearly] at hc
  exact (p.sharedLocalEntropy_truncated X f hf hkn).trans hc

theorem shared_independent_trace_completion_budget {F : Family α} (hF : UnionClosed F)
    (p : FiniteLaw F) (coord : ℕ → α)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) {k n : ℕ} (hkn : k ≤ n)
    (hzero : ∀ i < k, f i = fun _ => 0) :
    let X := fun (A : F) i => decide (coord i ∉ A.1)
    let P := p.map (bitPrefix X k)
    let R := (P.prod P).map FiniteLaw.andWord
    (∑ i ∈ Ico k n, p.sharedLocalEntropy X f hf i) ≤
      ∑ v : BitWord k, R.mass v * Real.log (Fintype.card {A : F // bitPrefix X k A = v}) := by
  have h := shared_completion_budget hF p coord f hf hkn
  dsimp only at h
  rw [p.unionPrefixLaw_zero_before _ f hf k hzero] at h
  exact h

end Frankl
