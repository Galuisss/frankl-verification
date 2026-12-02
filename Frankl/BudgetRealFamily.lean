import Frankl.BudgetMain

/-! The real-family conclusion from finite analytic comparisons. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

namespace MainComparisons

variable {Gc Gt : GainFunctional} {m lam mu z s₀ c : ℝ} {B E N K : ℝ → ℝ}
variable (C : MainComparisons Gc Gt m lam mu z s₀ c B E N K)

include C

theorem fibreAmplitude {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (total cut : ℕ) :
    p.FibreAmplitude X B m total cut (fun _ _ => C.amplitudeResponse)
      (fun _ _ => C.amplitude_admissible) := by
  intro v _ i _
  let r := p.conditionOr (bitPrefix X cut) v
  have h := r.protocol_transfer X (fun _ => C.amplitudeResponse)
    (fun _ => C.amplitude_admissible) i B (2*m-1) C.amplitude_minorant
  rw [r.posteriorValue_moment X i B] at h
  exact h

theorem rankValue_ge {Ω : Type} [Fintype Ω] {n : ℕ} (p : FiniteLaw Ω)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (f : Equiv.Perm (Fin n) → ℕ → ℝ → ℝ) (hf : ∀ σ i, AdmissibleResponse (f σ i))
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (w : ℝ)
    (hg : Gc p (p.posteriorValue (ordered σ) i) ≤ p.localGain (ordered σ) (f σ) (hf σ) m i) :
    analysisRank Gc p (p.posteriorValue (ordered σ) i) m lam mu B E N w ≤
      p.rankCoordinateValue ordered f hf B E N m lam mu σ i w := by
  have h := p.globalCoordinateBudget_ge_analysis (ordered σ) (f σ) (hf σ) i
    Gc m lam mu C.mu_nonneg hg
  unfold analysisRank FiniteLaw.rankCoordinateValue
  linarith

theorem tailMargin_lower {Ω : Type} [Fintype Ω] {core total : ℕ} (p : FiniteLaw Ω)
    (ordered : Equiv.Perm (Fin core) → Ω → ℕ → Bool)
    (f : Equiv.Perm (Fin core) → ℕ → ℝ → ℝ) (hf : ∀ σ i, AdmissibleResponse (f σ i))
    (σ : Equiv.Perm (Fin core))
    (he : ∀ i : Fin total, core ≤ i → p.localEntropy (ordered σ) i < z)
    (hs : ∀ i : Fin total, s₀-1/10^9 ≤ p.mean (p.posteriorValue (ordered σ) i))
    (hg : ∀ i : Fin total, core ≤ i →
      Gt p (p.posteriorValue (ordered σ) i) ≤ p.localGain (ordered σ) (f σ) (hf σ) m i) :
    ((core : ℝ)+1)*c*(∑ i : Fin total, if core ≤ i then p.localEntropy (ordered σ) i else 0) ≤
      p.tailMargin ordered f hf B m lam mu total σ := by
  let e := fun i : Fin total => if core ≤ i then p.localEntropy (ordered σ) i else 0
  let A := fun i : Fin total => if core ≤ i then
    p.globalCoordinateBudget (ordered σ) (f σ) (hf σ) m lam mu i else 0
  let D := fun (k : Fin (core+1)) (i : Fin total) =>
    if core ≤ i then p.cutContribution (ordered σ) B m k i else 0
  have hpoint (k : Fin (core+1)) (i : Fin total) : c*e i ≤ A i+D k i := by
    by_cases hi : core ≤ i
    · have ht := C.tail p (p.posteriorValue (ordered σ) i)
        (p.posteriorValue_mem (ordered σ) i)
        (by rw [← p.localEntropy_eq_mean]; exact he i hi) (hs i) (bitPrefix (ordered σ) k)
      have hb := p.globalCoordinateBudget_ge_analysis (ordered σ) (f σ) (hf σ) i
        Gt m lam mu C.mu_nonneg (hg i hi)
      simp only [e,A,D,ite_eq_left hi]
      rw [p.localEntropy_eq_mean]
      change _ ≤ p.globalCoordinateBudget (ordered σ) (f σ) (hf σ) m lam mu i +
        analysisCut p (p.posteriorValue (ordered σ) i) (bitPrefix (ordered σ) k) m B
      linarith
    · simp only [e,A,D,ite_eq_right hi,mul_zero,zero_add,le_refl]
  have H := sum_le_sum (s := (univ : Finset (Fin (core+1))))
    (fun k _ => sum_le_sum (s := (univ : Finset (Fin total))) (fun i _ => hpoint k i))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  simpa only [e,A,D,FiniteLaw.tailMargin,FiniteLaw.tailCutSum,Nat.cast_add,Nat.cast_one,
    mul_assoc,mul_left_comm] using H

end MainComparisons

theorem one_lt_card_of_maxFrequency_lt_one {α : Type} [DecidableEq α]
    (F : Family α) (hn : HasNonempty F) (hp : maxFrequency F < 1) : 1 < F.card := by
  classical
  by_contra hc
  have hne := hn.nonempty
  have hcard : F.card = 1 := by have hpos := hne.card_pos; omega
  obtain ⟨A,hFA⟩ := card_eq_one.mp hcard
  obtain ⟨B,hB,hBn⟩ := hn
  have hBA : B = A := by simpa only [hFA,mem_singleton] using hB
  obtain ⟨i,hi⟩ := hBn
  have his : i ∈ support F := mem_support.mpr ⟨B,hB,hi⟩
  have hf : frequency F i = 1 := by
    rw [hFA]
    have hiA : i ∈ A := hBA ▸ hi
    unfold frequency count
    rw [filter_eq_self.mpr (by
      intro D hD
      have hDA : D = A := mem_singleton.mp hD
      simpa only [hDA] using hiA)]
    norm_num
  have hm := frequency_le_maxFrequency his
  rw [hf] at hm
  linarith

/-- All finite-family work is discharged here. The arguments are precisely
the pointwise/protocol, rank-node and low-entropy analytic comparisons. -/
theorem family_frequency_gt_of_comparisons
    {Gc Gt : GainFunctional} {m lam mu z s₀ c : ℝ} {B E N K : ℝ → ℝ}
    (C : MainComparisons Gc Gt m lam mu z s₀ c B E N K)
    (hthreshold : 1-s₀+1/10^9 < 1)
    {α : Type} [Fintype α] [DecidableEq α] (F : Family α)
    (hF : UnionClosed F) (hn : HasNonempty F) : 1-s₀+1/10^9 < maxFrequency F := by
  classical
  by_contra hnot
  have hmax : maxFrequency F ≤ 1-s₀+1/10^9 := le_of_not_gt hnot
  have hcard := one_lt_card_of_maxFrequency_lt_one F hn (hmax.trans_lt hthreshold)
  have hne := hn.nonempty
  letI : Nonempty F := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform F
  let X : F → α → Bool := fun A i => decide (i ∉ A.1)
  let S := support F
  obtain ⟨G,L,hprune⟩ := exists_pruning (coordinateEntropy p X) z S
  obtain ⟨fallback,hfallback⟩ := hasNonempty_iff.mp hn
  let core := G.card
  let total := G.card+L.length
  have hcore : core ≤ total := Nat.le_add_right _ _
  let coord := coreTailCoordinate G L fallback
  let ordered := fun σ (A : F) => rowBits (coord σ) A.1
  let bits := fun (A : F) (i : Fin core) => X A ((G.equivFin).symm i).1
  have hcoverage (σ : Equiv.Perm (Fin core)) :
      ∀ i ∈ support F, ∃ j : Fin total, coord σ j = i :=
    coreTailCoordinate_covers G S L fallback hprune.partition σ
  have hordered (σ : Equiv.Perm (Fin core)) (A : F) (i : Fin core) :
      rowBits (coord σ) A.1 i = bits A (σ i) := by
    simp only [rowBits,coord,coreTailCoordinate_core,bits,X]
  have hmem (σ : Equiv.Perm (Fin core)) (i : Fin total) : coord σ i ∈ support F := by
    by_cases hi : i.val < core
    · have he : coord σ i = ((G.equivFin).symm (σ ⟨i,hi⟩)).1 := by
        exact coreTailCoordinate_core G L fallback σ ⟨i,hi⟩
      rw [he]
      exact hprune.core_subset ((G.equivFin).symm (σ ⟨i,hi⟩)).2
    · let t : Fin L.length := ⟨i.val-core,by dsimp [total,core] at *; omega⟩
      have hit : i.val = G.card+t.val := by dsimp [t,core]; omega
      change coreTailCoordinate G L fallback σ i.val ∈ support F
      rw [hit,coreTailCoordinate_tail]
      apply hprune.list_subset
      apply List.mem_toFinset.mpr
      apply List.mem_reverse.mp
      simpa only [Fin.getElem_fin] using
        (List.getElem_mem (l := L.reverse) (n := t.val) (by simpa only [List.length_reverse] using t.isLt))
  have hs (σ : Equiv.Perm (Fin core)) (i : Fin total) :
      s₀-1/10^9 ≤ p.mean (p.posteriorValue (ordered σ) i) :=
    uniform_posterior_mean_ge_reference F hne (coord σ) i (hmem σ i) s₀ hmax
  have hecore (σ : Equiv.Perm (Fin core)) (i : Fin core) : z ≤ p.localEntropy (ordered σ) i :=
    coreTailCoordinate_core_entropy p X hprune fallback σ i
  have hetail (σ : Equiv.Perm (Fin core)) (i : Fin total) (hi : core ≤ i) :
      p.localEntropy (ordered σ) i < z := by
    let t : Fin L.length := ⟨i.val-core,by dsimp [total,core] at *; omega⟩
    have hit : i.val = G.card+t.val := by dsimp [t,core]; omega
    rw [hit]
    exact coreTailCoordinate_tail_entropy p X hprune fallback σ t
  choose fg hfg hgain using (fun σ : Equiv.Perm (Fin core) => C.global_response p (ordered σ))
  let ff := fun (_σ : Equiv.Perm (Fin core)) (_k : Fin (core+1))
    (_v : BitWord _k) (_i : ℕ) => C.amplitudeResponse
  have hff : ∀ σ k v i, AdmissibleResponse (ff σ k v i) := fun _ _ _ _ => C.amplitude_admissible
  have hamp : ∀ σ (k : Fin (core+1)), p.FibreAmplitude (ordered σ) B m total k (ff σ k) (hff σ k) :=
    fun σ k => C.fibreAmplitude p (ordered σ) total k
  have hgt (σ : Equiv.Perm (Fin core)) (i : Fin total) (hi : core ≤ i) :
      Gt p (p.posteriorValue (ordered σ) i) ≤ p.localGain (ordered σ) (fg σ) (hfg σ) m i := by
    simpa only [ite_eq_left (hetail σ i hi)] using hgain σ i
  have htailLower (σ : Equiv.Perm (Fin core)) :=
    C.tailMargin_lower p ordered fg hfg σ (hetail σ) (hs σ) (hgt σ)
  have he0 (σ : Equiv.Perm (Fin core)) :
      0 ≤ ∑ i : Fin total, if core ≤ i then p.localEntropy (ordered σ) i else 0 := by
    apply sum_nonneg
    intro i _
    split_ifs
    · exact p.conditionalEntropyOf_nonneg _ _
    · rfl
  have htail (σ : Equiv.Perm (Fin core)) : 0 ≤ p.tailMargin ordered fg hfg B m lam mu total σ := by
    exact (mul_nonneg (mul_nonneg (by positivity) C.tail_positive.le) (he0 σ)).trans (htailLower σ)
  by_cases hcpos : 0 < core
  · apply actual_core_tail_rank_contradiction hF hne core total hcpos hcore coord hcoverage bits hordered
      fg hfg ff hff B E N K m lam mu C.q_nonneg C.lam_nonneg C.mu_nonneg C.potential hamp htail
      (fun σ i => analysisRank Gc p (p.posteriorValue (ordered σ) i) m lam mu B E N)
    · intro σ i
      exact analysisRank_concave ..
    · intro σ i j hj
      have he := hecore σ i
      rw [p.localEntropy_eq_mean] at he
      exact C.rank_nodes p (p.posteriorValue (ordered σ) i)
        (p.posteriorValue_mem (ordered σ) i) he (hs σ (Fin.castLE hcore i)) ⟨j,by omega⟩
    · intro σ i
      have hg : Gc p (p.posteriorValue (ordered σ) i) ≤ p.localGain (ordered σ) (fg σ) (hfg σ) m i := by
        simpa only [ite_eq_right (not_lt.mpr (hecore σ i))] using hgain σ i
      exact C.rankValue_ge p ordered fg hfg σ i _ hg
  · have hz : core = 0 := Nat.eq_zero_of_not_pos hcpos
    have hH : 0 < p.entropy := by
      have he : p.entropy = Real.log F.card := by
        simpa only [p,Fintype.card_coe] using FiniteLaw.entropy_uniform (α := F)
      rw [he]
      exact Real.log_pos (by exact_mod_cast hcard)
    have hsum (σ : Equiv.Perm (Fin core)) :
        (∑ i : Fin total, if core ≤ i then p.localEntropy (ordered σ) i else 0) = p.entropy := by
      have hall (i : Fin total) : core ≤ i := by rw [hz]; exact Nat.zero_le _
      simp_rw [ite_eq_left (hall _)]
      rw [FiniteLaw.sum_fin_nat total (fun i => p.localEntropy (ordered σ) i)]
      have he := uniform_family_entropy_chain F hne (coord σ) total (hcoverage σ)
      have hlog : p.entropy = Real.log F.card := by
        simpa only [p,Fintype.card_coe] using FiniteLaw.entropy_uniform (α := F)
      exact he.trans hlog.symm
    have hstrict (σ : Equiv.Perm (Fin core)) : 0 < p.tailMargin ordered fg hfg B m lam mu total σ := by
      have h := htailLower σ
      rw [hsum σ] at h
      exact (mul_pos (mul_pos (by positivity) C.tail_positive) hH).trans_le h
    have hbudget := actual_core_tail_combined_budget hF hne core total hcore coord hcoverage bits hordered
      fg hfg ff hff B E N K m lam mu C.q_nonneg C.lam_nonneg C.mu_nonneg C.potential hamp
    have hempty (σ : Equiv.Perm (Fin core)) :
        (∑ i : Fin core, p.rankCoordinateValue ordered fg hfg B E N m lam mu σ i
          ((core-i.val : ℕ)/((core : ℝ)+1))) = 0 := by
      apply sum_eq_zero
      intro i _
      exact False.elim (by have hi := i.isLt; omega)
    have hpositive (σ : Equiv.Perm (Fin core)) :
        0 < ((core : ℝ)+1)*p.globalProtocolBudget (ordered σ) (fg σ) (hfg σ) m lam mu total +
          (∑ i : Fin core,p.rankFibreCharge ordered B E N σ i) +
          (∑ k : Fin (core+1),p.tailCutSum (ordered σ) B m core total k) := by
      rw [p.combined_budget_identity hcore ordered fg hfg B E N m lam mu σ,
        hempty σ,mul_zero,zero_add]
      exact hstrict σ
    have hp := sum_pos (s := (univ : Finset (Equiv.Perm (Fin core))))
      (fun σ _ => hpositive σ) univ_nonempty
    linarith

end Frankl
