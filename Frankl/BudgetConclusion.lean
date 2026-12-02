import Frankl.BudgetRandomOrder
import Frankl.PrefixOrder
import Frankl.BudgetFrequency

/-! Pairing the actual core/tail budget with rank certificates. -/

noncomputable section
namespace Frankl

open Finset
open scoped BigOperators

theorem reverse_rank_positive {n : ℕ} (hn : 0 < n) (J : Fin n → ℝ → ℝ)
    (hconc : ∀ i, ConcaveOn ℝ (Set.Icc 0 1) (J i))
    (hnodes : ∀ i j, j ≤ 24 → rankNode j-134/10^9 ≤ J i ((j : ℝ)/24)) :
    0 < ∑ i : Fin n, J i ((n-i.val : ℕ)/((n : ℝ)+1)) := by
  let f : ℕ → ℝ → ℝ := fun j w => if hj : j < n then J (Fin.rev ⟨j,hj⟩) w else 0
  have h := rank_positive_of_affine_bounds hn f
    (fun j hj => by simpa only [f,dite_eq_left hj] using hconc (Fin.rev ⟨j,hj⟩))
    (fun j hj r hr => by simpa only [f,dite_eq_left hj] using hnodes (Fin.rev ⟨j,hj⟩) r hr)
  have hs : (∑ j ∈ range n, f j (((j : ℝ)+1)/(n+1))) =
      ∑ j : Fin n, J j.rev (((j : ℝ)+1)/(n+1)) := by
    rw [sum_fin_eq_sum_range]
  rw [hs] at h
  have he := Equiv.sum_comp (Fin.revPerm (n := n))
    (fun j : Fin n => J j ((n-j.val : ℕ)/((n : ℝ)+1)))
  have hw (j : Fin n) : n-j.rev.val = j.val+1 := by simp only [Fin.rev]; omega
  simp only [Fin.revPerm_apply,hw,Nat.cast_add,Nat.cast_one] at he
  rw [← he]
  exact h

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]

def globalCoordinateBudget (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i))
    (m lam mu : ℝ) (i : ℕ) : ℝ :=
  lam*(p.independentLocalEntropy X i-p.localEntropy X i) +
    mu*p.localGain X f hf m i - 2*mu*(m-p.bitMean X i)*p.localEntropy X i

def rankCoordinateValue {n : ℕ} (p : FiniteLaw Ω)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (f : Equiv.Perm (Fin n) → ℕ → ℝ → ℝ) (hf : ∀ σ i, AdmissibleResponse (f σ i))
    (B E N : ℝ → ℝ) (m lam mu : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (w : ℝ) : ℝ :=
  p.globalCoordinateBudget (ordered σ) (f σ) (hf σ) m lam mu i +
    w*p.mean (fun ω => E (p.posteriorValue (ordered σ) i ω)) +
    (1-w)*p.mean (fun ω => N (p.posteriorValue (ordered σ) i ω)) +
    (1-w)/2*(p.mean (fun ω => B (p.posteriorValue (ordered σ) i ω)))^2

def tailMargin {n : ℕ} (p : FiniteLaw Ω)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (f : Equiv.Perm (Fin n) → ℕ → ℝ → ℝ) (hf : ∀ σ i, AdmissibleResponse (f σ i))
    (B : ℝ → ℝ) (m lam mu : ℝ) (total : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((n : ℝ)+1)*(∑ i : Fin total, if n ≤ i then
    p.globalCoordinateBudget (ordered σ) (f σ) (hf σ) m lam mu i else 0) +
    ∑ k : Fin (n+1), p.tailCutSum (ordered σ) B m n total k

theorem sum_fin_split {n total : ℕ} (h : n ≤ total) (g : ℕ → ℝ) :
    (∑ i : Fin total, g i) =
      (∑ i : Fin n, g i) + ∑ i : Fin total, if n ≤ i then g i else 0 := by
  rw [sum_fin_nat total g,sum_fin_nat n g,
    sum_fin_nat total (fun i => if n ≤ i then g i else 0)]
  have hf : (range total).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · exact And.right
    · intro hi
      exact ⟨hi.trans_le h,hi⟩
  have hs := sum_filter_add_sum_filter_not (range total) (fun i => i < n) g
  rw [hf] at hs
  simp only [sum_filter,not_lt] at hs
  exact hs.symm

theorem rank_coordinate_identity {n : ℕ} (p : FiniteLaw Ω)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (f : Equiv.Perm (Fin n) → ℕ → ℝ → ℝ) (hf : ∀ σ i, AdmissibleResponse (f σ i))
    (B E N : ℝ → ℝ) (m lam mu : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((n : ℝ)+1)*p.globalCoordinateBudget (ordered σ) (f σ) (hf σ) m lam mu i +
      p.rankFibreCharge ordered B E N σ i =
    ((n : ℝ)+1)*p.rankCoordinateValue ordered f hf B E N m lam mu σ i
      ((n-i.val : ℕ)/((n : ℝ)+1)) := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  have hi : i.val ≤ n := i.isLt.le
  simp only [rankCoordinateValue,rankFibreCharge,Nat.cast_sub hi]
  field_simp
  ring

theorem combined_budget_identity {n total : ℕ} (h : n ≤ total) (p : FiniteLaw Ω)
    (ordered : Equiv.Perm (Fin n) → Ω → ℕ → Bool)
    (f : Equiv.Perm (Fin n) → ℕ → ℝ → ℝ) (hf : ∀ σ i, AdmissibleResponse (f σ i))
    (B E N : ℝ → ℝ) (m lam mu : ℝ) (σ : Equiv.Perm (Fin n)) :
    ((n : ℝ)+1)*p.globalProtocolBudget (ordered σ) (f σ) (hf σ) m lam mu total +
      (∑ i : Fin n, p.rankFibreCharge ordered B E N σ i) +
      (∑ k : Fin (n+1), p.tailCutSum (ordered σ) B m n total k) =
    ((n : ℝ)+1)*(∑ i : Fin n, p.rankCoordinateValue ordered f hf B E N m lam mu σ i
      ((n-i.val : ℕ)/((n : ℝ)+1))) + p.tailMargin ordered f hf B m lam mu total σ := by
  change ((n : ℝ)+1)*(∑ i : Fin total, p.globalCoordinateBudget
    (ordered σ) (f σ) (hf σ) m lam mu i) + _ + _ = _
  rw [sum_fin_split h]
  unfold tailMargin
  simp only [mul_add,mul_sum]
  simp_rw [← p.rank_coordinate_identity ordered f hf B E N m lam mu σ]
  rw [sum_add_distrib]
  ring

end FiniteLaw

variable {α : Type*} [DecidableEq α]

/-- Positive certified core ranks contradict the actual family budget once
the removed-coordinate margin is nonnegative. Columns may have unequal means. -/
theorem actual_core_tail_rank_contradiction {F : Family α} (hF : UnionClosed F)
    (hne : F.Nonempty) (core total : ℕ) (hcpos : 0 < core) (hcore : core ≤ total)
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
    (∀ σ, 0 ≤ p.tailMargin ordered fg hfg B m lam mu total σ) →
    ∀ J : Equiv.Perm (Fin core) → Fin core → ℝ → ℝ,
      (∀ σ i, ConcaveOn ℝ (Set.Icc 0 1) (J σ i)) →
      (∀ σ i j, j ≤ 24 → rankNode j-134/10^9 ≤ J σ i ((j : ℝ)/24)) →
      (∀ σ i, J σ i ((core-i.val : ℕ)/((core : ℝ)+1)) ≤
        p.rankCoordinateValue ordered fg hfg B E N m lam mu σ i
          ((core-i.val : ℕ)/((core : ℝ)+1))) → False := by
  letI : Nonempty {A // A ∈ F} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let p := FiniteLaw.uniform {A // A ∈ F}
  let ordered := fun σ (A : {A // A ∈ F}) => rowBits (coord σ) A.1
  dsimp only
  intro hgain htail J hconc hnodes hlower
  have hbudget := actual_core_tail_combined_budget hF hne core total hcore coord hcoverage
    bits hordered fg hfg ff hff B E N K m lam mu hm hlam hmu hcert hgain
  have hpos (σ : Equiv.Perm (Fin core)) :
      0 < ((core : ℝ)+1)*p.globalProtocolBudget (ordered σ) (fg σ) (hfg σ) m lam mu total +
        (∑ i : Fin core, p.rankFibreCharge ordered B E N σ i) +
        (∑ k : Fin (core+1), p.tailCutSum (ordered σ) B m core total k) := by
    rw [p.combined_budget_identity hcore ordered fg hfg B E N m lam mu σ]
    have hr := reverse_rank_positive hcpos (J σ) (hconc σ) (hnodes σ)
    have hr' := sum_le_sum (s := (univ : Finset (Fin core))) (fun i _ => hlower σ i)
    have hsum : 0 < ∑ i : Fin core, p.rankCoordinateValue ordered fg hfg B E N m lam mu σ i
        ((core-i.val : ℕ)/((core : ℝ)+1)) := hr.trans_le hr'
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hsum) (htail σ)
  have hs := sum_pos (s := (univ : Finset (Equiv.Perm (Fin core))))
    (fun σ _ => hpos σ) univ_nonempty
  linarith

end Frankl
