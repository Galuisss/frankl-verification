import Frankl.EntropyTransport
import Frankl.Moments

/-! Entropy-stable weighted laws and couplings. -/

noncomputable section
namespace Frankl

open scoped BigOperators
open Finset

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

structure Coupling (p : FiniteLaw α) (q : FiniteLaw β) where
  law : FiniteLaw (α × β)
  left : law.map Prod.fst = p
  right : law.map Prod.snd = q

def diagonalCoupling (p : FiniteLaw α) : Coupling p p where
  law := p.map (fun a => (a,a))
  left := by rw [map_map]; exact map_id p
  right := by rw [map_map]; exact map_id p

theorem exists_nonzero_preimage (p : FiniteLaw α) (f : α → β) (b : β)
    (hb : (p.map f).mass b ≠ 0) : ∃ a, f a = b ∧ p.mass a ≠ 0 := by
  classical
  by_contra h
  apply hb
  rw [map_mass]
  apply sum_eq_zero
  intro a _
  by_cases ha : f a = b
  · have hp : p.mass a = 0 := by
      by_contra hp
      exact h ⟨a,ha,hp⟩
    simp only [ha,ite_true,hp]
  · simp only [ite_eq_right ha]

/-- Finite Gibbs inequality, allowing zero entries outside the output support. -/
theorem entropy_le_crossEntropy (p q : FiniteLaw α)
    (hsupport : ∀ a, p.mass a ≠ 0 → q.mass a ≠ 0) :
    p.entropy ≤ p.mean (fun a => -Real.log (q.mass a)) := by
  have h (a : α) : Real.negMulLog (p.mass a) + p.mass a * Real.log (q.mass a) ≤
      q.mass a-p.mass a := by
    by_cases hp : p.mass a = 0
    · simpa only [hp,Real.negMulLog_zero,zero_mul,add_zero,sub_zero] using q.nonneg a
    · have hq := hsupport a hp
      have hp' : 0 < p.mass a := lt_of_le_of_ne (p.nonneg a) (Ne.symm hp)
      have hq' : 0 < q.mass a := lt_of_le_of_ne (q.nonneg a) (Ne.symm hq)
      have hl := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hq' hp')) (p.nonneg a)
      rw [Real.log_div hq hp] at hl
      simp only [mul_sub,mul_div_cancel₀ _ hp,mul_one] at hl
      unfold Real.negMulLog
      linarith
  have H := sum_le_sum (s := (univ : Finset α)) (fun a _ => h a)
  simp only [sum_add_distrib,sum_sub_distrib,p.total,q.total,sub_self] at H
  change (∑ a,Real.negMulLog (p.mass a)) ≤ ∑ a,p.mass a * -Real.log (q.mass a)
  simp only [mul_neg,sum_neg_distrib]
  linarith

def blend (p q : FiniteLaw α) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : FiniteLaw α where
  mass a := (1-t)*p.mass a+t*q.mass a
  nonneg a := add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (p.nonneg a))
    (mul_nonneg ht₀ (q.nonneg a))
  total := by simp [sum_add_distrib,← mul_sum,p.total,q.total]

theorem entropy_blend_strict (p q : FiniteLaw α) (hpq : p ≠ q)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    (1-t)*p.entropy+t*q.entropy < (p.blend q t ht₀.le ht₁.le).entropy := by
  have hne : ∃ a, p.mass a ≠ q.mass a := by
    by_contra h
    push_neg at h
    exact hpq (FiniteLaw.ext (funext h))
  have hle (a : α) : (1-t)*Real.negMulLog (p.mass a)+t*Real.negMulLog (q.mass a) ≤
      Real.negMulLog ((1-t)*p.mass a+t*q.mass a) :=
    Real.concaveOn_negMulLog.2 (p.nonneg a) (q.nonneg a) (sub_nonneg.mpr ht₁.le)
      ht₀.le (by ring)
  obtain ⟨a,ha⟩ := hne
  have hlt : (1-t)*Real.negMulLog (p.mass a)+t*Real.negMulLog (q.mass a) <
      Real.negMulLog ((1-t)*p.mass a+t*q.mass a) :=
    Real.strictConcaveOn_negMulLog.2 (p.nonneg a) (q.nonneg a) ha (sub_pos.mpr ht₁)
      ht₀ (by ring)
  have h := sum_lt_sum (s := (univ : Finset α)) (fun a _ => hle a) ⟨a,mem_univ _,hlt⟩
  simpa only [sum_add_distrib,← mul_sum,entropy,blend] using h

theorem entropy_blend_swap_gt [DecidableEq α] (p : FiniteLaw α) (a b : α) (hab : p.mass a ≠ p.mass b)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    p.entropy < (p.blend (p.map (Equiv.swap a b)) t ht₀.le ht₁.le).entropy := by
  classical
  have hpq : p ≠ p.map (Equiv.swap a b) := by
    intro he
    have hm := congrArg (fun q : FiniteLaw α => q.mass a) he
    rw [map_equiv_mass] at hm
    simp only [Equiv.symm_swap,Equiv.swap_apply_left] at hm
    exact hab hm
  have hs := p.entropy_map_eq_of_injective (Equiv.swap a b) (Equiv.swap a b).injective
  have h := p.entropy_blend_strict (p.map (Equiv.swap a b)) hpq t ht₀ ht₁
  rw [hs] at h
  convert h using 1
  ring

variable [SemilatticeSup α]

def StableUnderUnion (p : FiniteLaw α) : Prop :=
  ∀ c : Coupling p p, (c.law.map (fun z => z.1 ⊔ z.2)).entropy ≤ p.entropy

theorem diagonal_union_entropy (p : FiniteLaw α) :
    ((p.diagonalCoupling).law.map (fun z => z.1 ⊔ z.2)).entropy = p.entropy := by
  change ((p.map (fun a => (a,a))).map (fun z => z.1 ⊔ z.2)).entropy = _
  rw [map_map]
  have he : (fun z : α × α => z.1 ⊔ z.2) ∘ (fun a => (a,a)) = id := by
    funext a
    exact sup_idem a
  rw [he,map_id]

/-- Increasing weights on a union-closed support prevent entropy increase
under every coupling, with the diagonal attaining equality. -/
theorem stableUnderUnion_of_increasing (p : FiniteLaw α)
    (hclosed : ∀ a b, p.mass a ≠ 0 → p.mass b ≠ 0 → p.mass (a ⊔ b) ≠ 0)
    (hmono : ∀ a b, a ≤ b → p.mass a ≠ 0 → p.mass b ≠ 0 → p.mass a ≤ p.mass b) :
    p.StableUnderUnion := by
  intro c
  let U : α × α → α := fun z => z.1 ⊔ z.2
  have hleft (z : α × α) (hz : c.law.mass z ≠ 0) : p.mass z.1 ≠ 0 := by
    intro hzero
    have he : (c.law.map Prod.fst).mass z.1 = 0 := by rw [c.left]; exact hzero
    exact hz (c.law.mass_eq_zero_of_map_mass_zero Prod.fst z.1 he z rfl)
  have hright (z : α × α) (hz : c.law.mass z ≠ 0) : p.mass z.2 ≠ 0 := by
    intro hzero
    have he : (c.law.map Prod.snd).mass z.2 = 0 := by rw [c.right]; exact hzero
    exact hz (c.law.mass_eq_zero_of_map_mass_zero Prod.snd z.2 he z rfl)
  have hsupp (a : α) (ha : (c.law.map U).mass a ≠ 0) : p.mass a ≠ 0 := by
    obtain ⟨z,hza,hz⟩ := c.law.exists_nonzero_preimage U a ha
    rw [← hza]
    exact hclosed z.1 z.2 (hleft z hz) (hright z hz)
  have hg := (c.law.map U).entropy_le_crossEntropy p hsupp
  change (c.law.map U).entropy ≤ (c.law.map U).mean (fun a => -Real.log (p.mass a)) at hg
  rw [mean, c.law.sum_map U] at hg
  have hm : (∑ z, c.law.mass z * -Real.log (p.mass (U z))) ≤
      ∑ z, c.law.mass z * -Real.log (p.mass z.1) := by
    apply sum_le_sum
    intro z _
    by_cases hz : c.law.mass z = 0
    · simp only [hz,zero_mul,le_refl]
    · have hl := hleft z hz
      have hu := hclosed z.1 z.2 hl (hright z hz)
      have hw := hmono z.1 (U z) le_sup_left hl hu
      have hp : 0 < p.mass z.1 := lt_of_le_of_ne (p.nonneg _) (Ne.symm hl)
      exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hp hw)) (c.law.nonneg z)
  have he : (∑ z, c.law.mass z * -Real.log (p.mass z.1)) = p.entropy := by
    rw [← c.law.sum_map Prod.fst (fun a => -Real.log (p.mass a)),c.left]
    simp only [entropy,Real.negMulLog,mul_neg,neg_mul]
  exact hg.trans (hm.trans_eq he)

end FiniteLaw
end Frankl
