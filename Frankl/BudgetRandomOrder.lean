import Frankl.BudgetAssembly

/-! Random-order accounting for actual early and late posterior potentials. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

theorem cutContribution_global_potential_lower
    (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B E N K : ℝ → ℝ) (m : ℝ) (k i : ℕ)
    (hcert : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      E a + N x + K a*(x-a) ≤ (a-m)*Real.binEntropy x) :
    (p.map (bitPrefix X k)).mean (fun y =>
      E ((p.conditionOr (bitPrefix X k) y).mean (p.posteriorValue X i))) +
    p.mean (fun ω => N (p.posteriorValue X i ω)) +
    (p.mean (fun ω => B (p.posteriorValue X i ω)))^2/2 ≤ p.cutContribution X B m k i := by
  let Y := bitPrefix X k
  let L := p.posteriorValue X i
  let r := p.conditionOr Y
  have ha (y) : (r y).mean L ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact (r y).mean_nonneg (fun ω => (p.posteriorValue_mem X i ω).1)
    · simpa only [mean_const] using
        (r y).mean_mono (fun ω => (p.posteriorValue_mem X i ω).2)
  have h (y) : E ((r y).mean L) + (r y).mean (fun ω => N (L ω)) ≤
      ((r y).mean L-m)*(r y).mean (fun ω => Real.binEntropy (L ω)) := by
    have H := (r y).mean_mono fun ω =>
      hcert ((r y).mean L) (ha y) (L ω) (p.posteriorValue_mem X i ω)
    simpa only [mean_add,mean_const,mean_smul,mean_sub,sub_self,mul_zero,add_zero] using H
  have H := (p.map Y).mean_mono h
  dsimp only [r,L] at H
  simp only [mean_add,mean_condition,mean_cond_mul] at H
  have hs := (p.map Y).sq_mean_le_mean_sq
    (fun y => (p.conditionOr Y y).mean (fun ω => B (p.posteriorValue X i ω)))
  rw [mean_condition] at hs
  unfold cutContribution
  linarith

def earlyPotential {n k : ℕ} (p : FiniteLaw Ω) (bits : Ω → Fin n → Bool)
    (E : ℝ → ℝ) (observed : Fin k → Fin n) (target : Fin n) : ℝ :=
  let Y := fun ω j => bits ω (observed j)
  (p.map Y).mean (fun v => E (((p.conditionOr Y v).map (fun ω => bits ω target)).mass true))

theorem earlyPotential_eq {n : ℕ} (p : FiniteLaw Ω) (bits : Ω → Fin n → Bool)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (hordered : ∀ σ ω (i : Fin n), ordered σ ω i = bits ω (σ i))
    (E : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (k i : Fin n) (hki : k ≤ i) :
    (p.map (bitPrefix (ordered σ) k)).mean (fun v =>
      E ((p.conditionOr (bitPrefix (ordered σ) k) v).mean (p.posteriorValue (ordered σ) i))) =
      p.earlyPotential bits E (orderPrefix σ k) (σ i) := by
  have hp : bitPrefix (ordered σ) k = (fun ω j => bits ω (orderPrefix σ k j)) := by
    funext ω j
    exact hordered σ ω ⟨j,lt_trans j.isLt k.isLt⟩
  unfold earlyPotential
  rw [← hp]
  change (∑ v, (p.map (bitPrefix (ordered σ) k)).mass v *
    E ((p.conditionOr (bitPrefix (ordered σ) k) v).mean (p.posteriorValue (ordered σ) i))) =
    ∑ v, (p.map (bitPrefix (ordered σ) k)).mass v *
      E (((p.conditionOr (bitPrefix (ordered σ) k) v).map (fun ω => bits ω (σ i))).mass true)
  apply sum_congr rfl
  intro v _
  by_cases hv : (p.map (bitPrefix (ordered σ) k)).mass v = 0
  · simp only [hv,zero_mul]
  · have hm := p.bitMean_condition_prefix (ordered σ) hki v hv
    rw [← hm]
    have hb : (fun ω => ordered σ ω i) = (fun ω => bits ω (σ i)) := funext (fun ω => hordered σ ω i)
    unfold bitMean
    rw [hb]

theorem earlyPotential_next {n : ℕ} (p : FiniteLaw Ω) (bits : Ω → Fin n → Bool)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (hordered : ∀ σ ω (i : Fin n), ordered σ ω i = bits ω (σ i))
    (E : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    p.earlyPotential bits E (orderPrefix σ k) (σ k) =
      p.mean (fun ω => E (p.posteriorValue (ordered σ) k ω)) := by
  rw [← p.earlyPotential_eq bits ordered hordered E σ k k le_rfl]
  calc
    _ = (p.map (bitPrefix (ordered σ) k)).mean
        (fun v => E (p.bitPosterior (ordered σ) k v)) := by
      change (∑ v, (p.map (bitPrefix (ordered σ) k)).mass v *
        E ((p.conditionOr (bitPrefix (ordered σ) k) v).mean (p.posteriorValue (ordered σ) k))) =
        ∑ v, (p.map (bitPrefix (ordered σ) k)).mass v * E (p.bitPosterior (ordered σ) k v)
      apply sum_congr rfl
      intro v _
      by_cases hv : (p.map (bitPrefix (ordered σ) k)).mass v = 0
      · simp only [hv,zero_mul]
      · have hm := p.bitMean_condition_prefix (ordered σ) le_rfl v hv
        rw [← hm]
        rfl
    _ = _ := p.sum_map (bitPrefix (ordered σ) k)
      (fun v => E (p.bitPosterior (ordered σ) k v))

def rankFibreCharge {n : ℕ} (p : FiniteLaw Ω)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool) (B E N : ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  (n-i.val : ℕ) * p.mean (fun ω => E (p.posteriorValue (ordered σ) i ω)) +
    ((i.val : ℝ)+1) * (p.mean (fun ω => N (p.posteriorValue (ordered σ) i ω)) +
      (p.mean (fun ω => B (p.posteriorValue (ordered σ) i ω)))^2/2)

/-- The permutation identity applies to early conditional means of the actual
late posteriors. This is the exact, unnormalized rank accounting. -/
theorem random_order_fibre_lower {n : ℕ}
    (p : FiniteLaw Ω) (bits : Ω → Fin n → Bool)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (hordered : ∀ σ ω (i : Fin n), ordered σ ω i = bits ω (σ i))
    (B E N K : ℝ → ℝ) (m : ℝ)
    (hcert : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      E a + N x + K a*(x-a) ≤ (a-m)*Real.binEntropy x) :
    (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, p.rankFibreCharge ordered B E N σ i) ≤
      ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Ici k,
        p.cutContribution (ordered σ) B m k j := by
  let early := fun (k : Fin n) (c : Fin k.val → Fin n) (j : Fin n) =>
    p.earlyPotential bits E c j
  let late := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) =>
    p.mean (fun ω => N (p.posteriorValue (ordered σ) j ω)) +
      (p.mean (fun ω => B (p.posteriorValue (ordered σ) j ω)))^2/2
  have H : (∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Ici k,
      (early k (orderPrefix σ k) (σ j) + late σ j)) ≤
      ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Ici k,
        p.cutContribution (ordered σ) B m k j := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro σ _
    apply sum_le_sum
    intro j hj
    have h := p.cutContribution_global_potential_lower (ordered σ) B E N K m k j hcert
    rw [p.earlyPotential_eq bits ordered hordered E σ k j (mem_Ici.mp hj)] at h
    simpa only [early,late,add_assoc] using h
  rw [random_cut_accounting early late] at H
  simp_rw [early,p.earlyPotential_next bits ordered hordered E] at H
  exact H

def FibreAmplitude (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ)
    (m : ℝ) (n k : ℕ) (f : BitWord k → ℕ → ℝ → ℝ)
    (hf : ∀ v i, AdmissibleResponse (f v i)) : Prop :=
  ∀ v, (p.map (bitPrefix X k)).mass v ≠ 0 → ∀ i : Fin n, k ≤ i →
    ((p.conditionOr (bitPrefix X k) v).mean
      (fun ω => B ((p.conditionOr (bitPrefix X k) v).posteriorValue X i ω)))^2 ≤
      (p.conditionOr (bitPrefix X k) v).localGain X (f v) (hf v) m i

theorem sum_Ici_eq_if {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    (∑ j ∈ Ici k, f j) = ∑ j : Fin n, if k ≤ j then f j else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp

def cutSum (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ)
    (m : ℝ) (total cut : ℕ) : ℝ :=
  ∑ i : Fin total, if cut ≤ i then p.cutContribution X B m cut i else 0

def tailCutSum (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ)
    (m : ℝ) (core total cut : ℕ) : ℝ :=
  ∑ i : Fin total, if core ≤ i then p.cutContribution X B m cut i else 0

theorem sum_fin_nat (n : ℕ) (g : ℕ → ℝ) :
    (∑ i : Fin n, g i) = ∑ i ∈ range n, g i := by
  rw [sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  rw [dite_eq_left (mem_range.mp hi)]

theorem cutSum_split (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ) (m : ℝ)
    {core total cut : ℕ} (hcore : core ≤ total) (hcut : cut ≤ core) :
    p.cutSum X B m total cut = p.cutSum X B m core cut + p.tailCutSum X B m core total cut := by
  unfold cutSum tailCutSum
  rw [sum_fin_nat total (fun i => if cut ≤ i then p.cutContribution X B m cut i else 0),
    sum_fin_nat core (fun i => if cut ≤ i then p.cutContribution X B m cut i else 0),
    sum_fin_nat total (fun i => if core ≤ i then p.cutContribution X B m cut i else 0)]
  let C := fun i => p.cutContribution X B m cut i
  have hs : (∑ i ∈ range total, if i < core then (if cut ≤ i then C i else 0) else 0) =
      ∑ i ∈ range core, if cut ≤ i then C i else 0 := by
    have h := sum_subset (s₁ := range core) (s₂ := range total) (range_mono hcore)
      (f := fun i => if i < core then (if cut ≤ i then C i else 0) else 0)
      (fun i _ hi => by
        have hni : ¬i < core := fun h => hi (mem_range.mpr h)
        simp only [ite_eq_right hni])
    rw [← h]
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_left (mem_range.mp hi)]
  rw [← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < core
  · simp only [ite_eq_left hi,ite_eq_right (not_le.mpr hi),add_zero]
    rfl
  · have hci : core ≤ i := Nat.le_of_not_lt hi
    simp only [ite_eq_right hi,ite_eq_left hci,ite_eq_left (hcut.trans hci),zero_add]

theorem cutSum_full (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ) (m : ℝ) (n : ℕ) :
    p.cutSum X B m n n = 0 := by
  unfold cutSum
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (not_le.mpr i.isLt)

theorem sum_cutSum_split (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (B : ℝ → ℝ) (m : ℝ)
    {core total : ℕ} (hcore : core ≤ total) :
    (∑ k : Fin (core+1), p.cutSum X B m total k) =
      (∑ k : Fin core, p.cutSum X B m core k) +
      ∑ k : Fin (core+1), p.tailCutSum X B m core total k := by
  have he (k : Fin (core+1)) := p.cutSum_split X B m hcore (Nat.le_of_lt_succ k.isLt)
  simp_rw [he]
  rw [sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,cutSum_full,add_zero]

end FiniteLaw

variable {α : Type*} [DecidableEq α]

/-- The random-order rank inequality on actual uniform union-closed rows.
No regularity assumption is used. -/
theorem actual_random_order_fibre_budget {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (n : ℕ) (coord : Equiv.Perm (Fin n) → ℕ → α)
    (hcoverage : ∀ σ i, i ∈ support F → ∃ j : Fin n, coord σ j = i)
    (bits : {A // A ∈ F} → Fin n → Bool)
    (hordered : ∀ σ A (i : Fin n), rowBits (coord σ) A.1 i = bits A (σ i))
    (f : (σ : Equiv.Perm (Fin n)) → (k : Fin n) → BitWord k → ℕ → ℝ → ℝ)
    (hf : ∀ σ k v i, AdmissibleResponse (f σ k v i))
    (B E N K : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ 2*m-1)
    (hcert : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      E a + N x + K a*(x-a) ≤ (a-m)*Real.binEntropy x) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    let ordered := fun σ (A : {A // A ∈ F}) => rowBits (coord σ) A.1
    (∀ σ (k : Fin n), p.FibreAmplitude (ordered σ) B m n k (f σ k) (hf σ k)) →
    (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, p.rankFibreCharge ordered B E N σ i) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let ordered := fun σ (A : {A // A ∈ F}) => rowBits (coord σ) A.1
  dsimp only
  intro hgain
  apply (p.random_order_fibre_lower bits ordered hordered B E N K m hcert).trans
  apply sum_nonpos
  intro k _
  apply sum_nonpos
  intro σ _
  rw [FiniteLaw.sum_Ici_eq_if]
  exact actual_cut_amplitude_budget hF hne (coord σ) n k (hcoverage σ)
    (f σ k) (hf σ k) B m hm (hgain σ k)

/-- Global and fibre budgets together, before division by the number of orders
and n+1 cuts. Each rank is allowed its own original posterior law. -/
theorem actual_random_order_combined_budget {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (n : ℕ) (coord : Equiv.Perm (Fin n) → ℕ → α)
    (hcoverage : ∀ σ i, i ∈ support F → ∃ j : Fin n, coord σ j = i)
    (bits : {A // A ∈ F} → Fin n → Bool)
    (hordered : ∀ σ A (i : Fin n), rowBits (coord σ) A.1 i = bits A (σ i))
    (fg : Equiv.Perm (Fin n) → ℕ → ℝ → ℝ)
    (hfg : ∀ σ i, AdmissibleResponse (fg σ i))
    (ff : (σ : Equiv.Perm (Fin n)) → (k : Fin n) → BitWord k → ℕ → ℝ → ℝ)
    (hff : ∀ σ k v i, AdmissibleResponse (ff σ k v i))
    (B E N K : ℝ → ℝ) (m lam mu : ℝ)
    (hm : 0 ≤ 2*m-1) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hcert : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      E a + N x + K a*(x-a) ≤ (a-m)*Real.binEntropy x) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    let ordered := fun σ (A : {A // A ∈ F}) => rowBits (coord σ) A.1
    (∀ σ (k : Fin n), p.FibreAmplitude (ordered σ) B m n k (ff σ k) (hff σ k)) →
    (∑ σ : Equiv.Perm (Fin n), (((n : ℝ)+1)*p.globalProtocolBudget
      (ordered σ) (fg σ) (hfg σ) m lam mu n +
        ∑ i : Fin n, p.rankFibreCharge ordered B E N σ i)) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let ordered := fun σ (A : {A // A ∈ F}) => rowBits (coord σ) A.1
  dsimp only
  intro hgain
  rw [sum_add_distrib]
  apply add_nonpos
  · apply sum_nonpos
    intro σ _
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (actual_global_protocol_budget hF hne (coord σ) n (hcoverage σ)
        (fg σ) (hfg σ) m lam mu hm hlam hmu)
  · exact actual_random_order_fibre_budget hF hne n coord hcoverage bits hordered
      ff hff B E N K m hm hcert hgain

/-- The core is randomly permuted and every removed coordinate is retained in
the tail. The full cut contributes its tail budget as well. -/
theorem actual_core_tail_combined_budget {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (core total : ℕ) (hcore : core ≤ total)
    (coord : Equiv.Perm (Fin core) → ℕ → α)
    (hcoverage : ∀ σ i, i ∈ support F → ∃ j : Fin total, coord σ j = i)
    (bits : {A // A ∈ F} → Fin core → Bool)
    (hordered : ∀ σ A (i : Fin core), rowBits (coord σ) A.1 i = bits A (σ i))
    (fg : Equiv.Perm (Fin core) → ℕ → ℝ → ℝ)
    (hfg : ∀ σ i, AdmissibleResponse (fg σ i))
    (ff : (σ : Equiv.Perm (Fin core)) → (k : Fin (core+1)) → BitWord k → ℕ → ℝ → ℝ)
    (hff : ∀ σ k v i, AdmissibleResponse (ff σ k v i))
    (B E N K : ℝ → ℝ) (m lam mu : ℝ)
    (hm : 0 ≤ 2*m-1) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hcert : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      E a + N x + K a*(x-a) ≤ (a-m)*Real.binEntropy x) :
    letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let p := FiniteLaw.uniform {A // A ∈ F}
    let ordered := fun σ (A : {A // A ∈ F}) => rowBits (coord σ) A.1
    (∀ σ (k : Fin (core+1)), p.FibreAmplitude
      (ordered σ) B m total k (ff σ k) (hff σ k)) →
    (∑ σ : Equiv.Perm (Fin core), (
      ((core : ℝ)+1)*p.globalProtocolBudget (ordered σ) (fg σ) (hfg σ) m lam mu total +
      (∑ i : Fin core, p.rankFibreCharge ordered B E N σ i) +
      (∑ k : Fin (core+1), p.tailCutSum (ordered σ) B m core total k))) ≤ 0 := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let ordered := fun σ (A : {A // A ∈ F}) => rowBits (coord σ) A.1
  dsimp only
  intro hgain
  have hfibre : (∑ σ : Equiv.Perm (Fin core), (
      (∑ k : Fin core, p.cutSum (ordered σ) B m core k) +
      (∑ k : Fin (core+1), p.tailCutSum (ordered σ) B m core total k))) ≤ 0 := by
    apply sum_nonpos
    intro σ _
    rw [← p.sum_cutSum_split (ordered σ) B m hcore]
    apply sum_nonpos
    intro k _
    exact actual_cut_amplitude_budget hF hne (coord σ) total k (hcoverage σ)
      (ff σ k) (hff σ k) B m hm (hgain σ k)
  have hrank := p.random_order_fibre_lower bits ordered hordered B E N K m hcert
  simp_rw [FiniteLaw.sum_Ici_eq_if] at hrank
  conv at hrank => rhs; rw [sum_comm]
  have hrank' : (∑ σ : Equiv.Perm (Fin core), ∑ i : Fin core,
      p.rankFibreCharge ordered B E N σ i) ≤
      ∑ σ : Equiv.Perm (Fin core), ∑ k : Fin core, p.cutSum (ordered σ) B m core k := hrank
  have hglobal : (∑ σ : Equiv.Perm (Fin core), ((core : ℝ)+1)*
      p.globalProtocolBudget (ordered σ) (fg σ) (hfg σ) m lam mu total) ≤ 0 := by
    apply sum_nonpos
    intro σ _
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (actual_global_protocol_budget hF hne (coord σ) total (hcoverage σ)
        (fg σ) (hfg σ) m lam mu hm hlam hmu)
  simp only [sum_add_distrib] at hfibre ⊢
  linarith

end Frankl
