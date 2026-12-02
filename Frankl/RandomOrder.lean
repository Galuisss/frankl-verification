import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

namespace Frankl
open Finset

variable {n : ℕ}

/-- The ordered list of coordinates observed strictly before position k. -/
def orderPrefix (σ : Equiv.Perm (Fin n)) (k : Fin n) (i : Fin k.val) : Fin n :=
  σ ⟨i, lt_trans i.isLt k.isLt⟩

/-- Swapping the next position with any later one preserves the observed
indices. Hence both give the same total over uniformly ordered coordinates. -/
theorem early_position_sum (k j : Fin n) (hj : k ≤ j)
    (E : (Fin k.val → Fin n) → Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), E (orderPrefix σ k) (σ j)) =
    ∑ σ : Equiv.Perm (Fin n), E (orderPrefix σ k) (σ k) := by
  let τ := Equiv.swap k j
  have hprefix (σ : Equiv.Perm (Fin n)) : orderPrefix (σ*τ) k = orderPrefix σ k := by
    funext i
    have h₁ : (⟨i.val, lt_trans i.isLt k.isLt⟩ : Fin n) < k := i.isLt
    exact congrArg σ (Equiv.swap_apply_of_ne_of_ne h₁.ne (lt_of_lt_of_le h₁ hj).ne)
  have H := Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm (Fin n) => E (orderPrefix σ k) (σ k))
  change (∑ σ : Equiv.Perm (Fin n), E (orderPrefix (σ*τ) k) ((σ*τ) k)) = _ at H
  simpa only [hprefix, Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left] using H

theorem remaining_early_sum (k : Fin n) (E : (Fin k.val → Fin n) → Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Ici k, E (orderPrefix σ k) (σ j)) =
    (n-k.val:ℕ) * ∑ σ : Equiv.Perm (Fin n), E (orderPrefix σ k) (σ k) := by
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ Ici k, ∑ σ : Equiv.Perm (Fin n), E (orderPrefix σ k) (σ k) :=
      sum_congr rfl fun j hj => early_position_sum k j (mem_Ici.mp hj) E
    _ = _ := by simp [Fin.card_Ici]

/-- A cut K∈{0,…,n} exposes the positions strictly smaller than K. Each
position j therefore appears in exactly j+1 late sums. The full cut contributes zero. -/
theorem remaining_late_sum (N : Fin n → ℝ) :
    (∑ k : Fin n, ∑ j ∈ Ici k, N j) = ∑ j : Fin n, ((j.val:ℝ)+1) * N j := by
  classical
  have H (k : Fin n) : (∑ j ∈ Ici k, N j) = ∑ j : Fin n, if k ≤ j then N j else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp
  simp_rw [H]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  have hs : univ.filter (fun k : Fin n => k ≤ j) = Iic j := by ext; simp
  simp [hs, Fin.card_Iic]

/-- The two cut contributions combined before dividing by n+1 and n!. -/
theorem random_cut_accounting
    (E : (k : Fin n) → (Fin k.val → Fin n) → Fin n → ℝ)
    (N : Equiv.Perm (Fin n) → Fin n → ℝ) :
    (∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Ici k,
      (E k (orderPrefix σ k) (σ j) + N σ j)) =
    ∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n,
      ((n-k.val:ℕ) * E k (orderPrefix σ k) (σ k) + ((k.val:ℝ)+1) * N σ k) := by
  simp_rw [sum_add_distrib]
  congr 1
  · simp_rw [remaining_early_sum, mul_sum]
    exact sum_comm
  · rw [sum_comm]
    exact sum_congr rfl (fun σ _ => remaining_late_sum (N σ))

end Frankl
