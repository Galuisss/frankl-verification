import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The central radix digit of a packed eleven-term dot product. -/

namespace Frankl.Certificate
open Finset

def laneBase : ℕ := 2^128

def packReverse (c : Fin 11 → ℕ) : ℕ := ∑ i, c i*laneBase^(10-i.val)

def packForward (x : Fin 11 → ℕ) : ℕ := ∑ i, x i*laneBase^i.val

private def lowerLanes (c x : Fin 11 → ℕ) : ℕ :=
  ∑ i, ∑ j, if j<i then c i*x j*laneBase^(10-i.val+j.val) else 0

private def upperLanes (c x : Fin 11 → ℕ) : ℕ :=
  ∑ i, ∑ j, if i<j then c i*x j*laneBase^(j.val-i.val-1) else 0

private theorem split_lane (c x : Fin 11 → ℕ) (i j : Fin 11) :
    c i*x j*laneBase^(10-i.val+j.val) =
      (if j<i then c i*x j*laneBase^(10-i.val+j.val) else 0) +
      (if j=i then c i*x j*laneBase^10 else 0) +
      laneBase^11*(if i<j then c i*x j*laneBase^(j.val-i.val-1) else 0) := by
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, h.ne, not_lt_of_gt h]
  · have he : 10-j.val+j.val=10 := by omega
    simp [he]
  · have he : 10-i.val+j.val=11+(j.val-i.val-1) := by omega
    simp only [not_lt_of_gt h, h.ne', ite_eq_left h, ite_false, zero_add]
    rw [he, pow_add]
    ring

private theorem packed_split (c x : Fin 11 → ℕ) :
    packReverse c*packForward x = lowerLanes c x +
      laneBase^10*(∑ i, c i*x i) + laneBase^11*upperLanes c x := by
  have hm (i : Fin 11) : (∑ j : Fin 11, if j=i then c i*x j*laneBase^10 else 0) =
      c i*x i*laneBase^10 := by simp
  calc
    packReverse c*packForward x = ∑ i, ∑ j, c i*x j*laneBase^(10-i.val+j.val) := by
      unfold packReverse packForward
      rw [Fintype.sum_mul_sum]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [pow_add]
      ring
    _ = ∑ i, ∑ j,
        ((if j<i then c i*x j*laneBase^(10-i.val+j.val) else 0) +
        (if j=i then c i*x j*laneBase^10 else 0) +
        laneBase^11*(if i<j then c i*x j*laneBase^(j.val-i.val-1) else 0)) := by
      apply sum_congr rfl
      intro i hi
      exact sum_congr rfl (fun j hj => split_lane c x i j)
    _ = _ := by
      simp only [lowerLanes, upperLanes, sum_add_distrib, hm, ← mul_sum, ← sum_mul]
      ring

private theorem lane_product_bound (c x : Fin 11 → ℕ)
    (hc : ∀ i, c i<2^64) (hx : ∀ i, x i<2^32) (i j : Fin 11) : c i*x j ≤ 2^96 := by
  calc c i*x j ≤ 2^64*2^32 := Nat.mul_le_mul (hc i).le (hx j).le
       _ = _ := by norm_num

private theorem lowerLanes_lt (c x : Fin 11 → ℕ)
    (hc : ∀ i, c i<2^64) (hx : ∀ i, x i<2^32) : lowerLanes c x<laneBase^10 := by
  have hB : 1 ≤ laneBase := by norm_num [laneBase]
  have ht (i j : Fin 11) :
      (if j<i then c i*x j*laneBase^(10-i.val+j.val) else 0) ≤ 2^96*laneBase^9 := by
    split_ifs with h
    · apply Nat.mul_le_mul (lane_product_bound c x hc hx i j)
      exact pow_le_pow_right' hB (by have hi := i.isLt; change j.val<i.val at h; omega)
    · exact Nat.zero_le _
  have H := sum_le_sum (s := univ) (fun (i : Fin 11) hi =>
    sum_le_sum (s := univ) (fun (j : Fin 11) hj => ht i j))
  have hsum : lowerLanes c x ≤ 121*2^96*laneBase^9 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    change lowerLanes c x ≤ _ at H
    convert H using 1
    ring
  exact hsum.trans_lt (by norm_num [laneBase])

private theorem middleLane_lt (c x : Fin 11 → ℕ)
    (hc : ∀ i, c i<2^64) (hx : ∀ i, x i<2^32) : (∑ i, c i*x i)<laneBase := by
  have H := sum_le_sum (s := univ) (fun (i : Fin 11) hi => lane_product_bound c x hc hx i i)
  have hsum : (∑ i, c i*x i) ≤ 11*2^96 := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using H
  exact hsum.trans_lt (by norm_num [laneBase])

theorem packed_middle (c x : Fin 11 → ℕ)
    (hc : ∀ i, c i<2^64) (hx : ∀ i, x i<2^32) :
    (packReverse c*packForward x/laneBase^10)%laneBase = ∑ i, c i*x i := by
  have hpos : 0<laneBase^10 := by norm_num [laneBase]
  have he : packReverse c*packForward x =
      lowerLanes c x + laneBase^10*((∑ i, c i*x i)+laneBase*upperLanes c x) := by
    rw [packed_split, show laneBase^11=laneBase^10*laneBase from pow_succ _ _]
    ring
  rw [he, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (lowerLanes_lt c x hc hx), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (middleLane_lt c x hc hx)]

end Frankl.Certificate
