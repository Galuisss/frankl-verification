import Frankl.EntropyWeighted

/-! Finite mass swaps preserving both row marginals. -/

noncomputable section
namespace Frankl.FiniteLaw

open scoped BigOperators
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem map_mass_eq_mean_indicator {β : Type*} [Fintype β] [DecidableEq β]
    (p : FiniteLaw α) (f : α → β) (b : β) :
    (p.map f).mass b = p.mean (fun a => if f a = b then 1 else 0) := by
  rw [map_mass]
  unfold mean
  apply sum_congr rfl
  intro a _
  by_cases ha : f a = b <;> simp [ha]

def swapLaw (p : FiniteLaw α) (a b : α) (hab : a ≠ b)
    (d : ℝ) (hd : 0 ≤ d) (hda : d ≤ p.mass a) (hdb : d ≤ p.mass b) :
    FiniteLaw (α × α) := by
  classical
  let R := fun x => p.mass x-(if x = a then d else 0)-(if x = b then d else 0)
  have hR (x) : 0 ≤ R x := by
    by_cases ha : x = a
    · subst x
      simp only [R,ite_true,ite_eq_right hab,sub_zero]
      exact sub_nonneg.mpr hda
    · by_cases hb : x = b
      · subst x
        simp only [R,ite_eq_right hab.symm,sub_zero,ite_true]
        exact sub_nonneg.mpr hdb
      · simp only [R,ite_eq_right ha,ite_eq_right hb,sub_zero]
        exact p.nonneg x
  refine ⟨fun z => (if z.1 = z.2 then R z.1 else 0) +
    (if z = (a,b) then d else 0) + (if z = (b,a) then d else 0),?_,?_⟩
  · intro z
    apply add_nonneg
    · apply add_nonneg
      · split_ifs <;> positivity [hR z.1]
      · split_ifs <;> positivity
    · split_ifs <;> positivity
  · simp only [sum_add_distrib]
    have hdiag : (∑ z : α × α, if z.1 = z.2 then R z.1 else 0) = ∑ x, R x := by
      simp [Fintype.sum_prod_type]
    rw [hdiag]
    simp only [R,sum_sub_distrib]
    simp [p.total]

theorem swapLaw_mean (p : FiniteLaw α) (a b : α) (hab : a ≠ b)
    (d : ℝ) (hd : 0 ≤ d) (hda : d ≤ p.mass a) (hdb : d ≤ p.mass b)
    (g : α × α → ℝ) :
    (p.swapLaw a b hab d hd hda hdb).mean g =
      p.mean (fun x => g (x,x)) + d*(g (a,b)+g (b,a)-g (a,a)-g (b,b)) := by
  classical
  let R := fun x => p.mass x-(if x = a then d else 0)-(if x = b then d else 0)
  have hdiag : (∑ z : α × α, (if z.1 = z.2 then R z.1 else 0)*g z) =
      ∑ x, R x*g (x,x) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    simp [ite_mul]
  have hc (x y : α) : (∑ z : α × α, (if z = (x,y) then d else 0)*g z) = d*g (x,y) := by
    simp [ite_mul]
  change (∑ z : α × α, ((if z.1 = z.2 then R z.1 else 0) +
    (if z = (a,b) then d else 0) + (if z = (b,a) then d else 0))*g z) = _
  simp only [add_mul,sum_add_distrib]
  rw [hdiag,hc,hc]
  simp only [R,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  simp only [Fintype.sum_ite_eq',mean]
  ring

def swapCoupling (p : FiniteLaw α) (a b : α) (hab : a ≠ b)
    (d : ℝ) (hd : 0 ≤ d) (hda : d ≤ p.mass a) (hdb : d ≤ p.mass b) : Coupling p p := by
  classical
  let q := p.swapLaw a b hab d hd hda hdb
  refine ⟨q,?_,?_⟩
  · ext x
    have h := p.swapLaw_mean a b hab d hd hda hdb (fun z => if z.1 = x then 1 else 0)
    have he := map_mass_eq_mean_indicator q Prod.fst x
    rw [he]
    change q.mean _ = _ at h
    rw [h]
    simp only [mean,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']
    ring
  · ext x
    have h := p.swapLaw_mean a b hab d hd hda hdb (fun z => if z.2 = x then 1 else 0)
    have he := map_mass_eq_mean_indicator q Prod.snd x
    rw [he]
    change q.mean _ = _ at h
    rw [h]
    simp only [mean,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']
    ring

theorem swapLaw_map_mass {β : Type*} [Fintype β] [DecidableEq β]
    (p : FiniteLaw α) (a b : α) (hab : a ≠ b)
    (d : ℝ) (hd : 0 ≤ d) (hda : d ≤ p.mass a) (hdb : d ≤ p.mass b)
    (f : α × α → β) (c : β) :
    ((p.swapLaw a b hab d hd hda hdb).map f).mass c =
      (p.map (fun x => f (x,x))).mass c + d*((if f (a,b) = c then 1 else 0) +
        (if f (b,a) = c then 1 else 0) - (if f (a,a) = c then 1 else 0) -
        (if f (b,b) = c then 1 else 0)) := by
  rw [map_mass_eq_mean_indicator,p.swapLaw_mean]
  rw [← map_mass_eq_mean_indicator p (fun x => f (x,x)) c]

theorem swapLaw_union_mass [SemilatticeSup α]
    (p : FiniteLaw α) (a b : α) (hab : a ≠ b)
    (d : ℝ) (hd : 0 ≤ d) (hda : d ≤ p.mass a) (hdb : d ≤ p.mass b) (c : α) :
    ((p.swapLaw a b hab d hd hda hdb).map (fun z => z.1 ⊔ z.2)).mass c =
      p.mass c+d*(2*(if a ⊔ b = c then 1 else 0) - (if a = c then 1 else 0) -
        (if b = c then 1 else 0)) := by
  rw [swapLaw_map_mass]
  have he : (fun x : α => x ⊔ x) = id := by funext x; exact sup_idem x
  rw [he,map_id]
  simp only [sup_comm b a,sup_idem]
  ring

end Frankl.FiniteLaw
