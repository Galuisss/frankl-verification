import Frankl.EntropyWeighted
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite independent words, empirical types and exponential estimates. -/

noncomputable section
namespace Frankl.FiniteLaw

attribute [local instance] Classical.propDecidable

open scoped BigOperators Topology
open Finset Filter

variable {α : Type*} [Fintype α] [DecidableEq α]

def iid (p : FiniteLaw α) (k : ℕ) : FiniteLaw (Fin k → α) where
  mass w := ∏ i, p.mass (w i)
  nonneg w := prod_nonneg (fun i _ => p.nonneg (w i))
  total := by
    rw [← Fintype.prod_sum]
    simp only [p.total,prod_const_one]

def typeCode {k : ℕ} (w : Fin k → α) : α → Fin (k+1) :=
  fun a => ⟨(univ.filter (fun i => w i = a)).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩

theorem iid_mass_by_type (p : FiniteLaw α) (k : ℕ) (w : Fin k → α) :
    (p.iid k).mass w = ∏ a, p.mass a ^ (typeCode w a).val := by
  change (∏ i, p.mass (w i)) = _
  rw [← prod_fiberwise (univ : Finset (Fin k)) w (fun i => p.mass (w i))]
  apply prod_congr rfl
  intro a _
  calc
    _ = ∏ i ∈ univ.filter (fun i => w i = a), p.mass a := by
      apply prod_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by simp [typeCode]

theorem iid_mass_eq_of_type (p : FiniteLaw α) {k : ℕ} {v w : Fin k → α}
    (h : typeCode v = typeCode w) : (p.iid k).mass v = (p.iid k).mass w := by
  rw [p.iid_mass_by_type,p.iid_mass_by_type,h]

theorem exists_likely_type (p : FiniteLaw α) (k : ℕ) :
    ∃ t : α → Fin (k+1),
      1/((k+1 : ℝ)^Fintype.card α) ≤ ((p.iid k).map typeCode).mass t := by
  let q := (p.iid k).map typeCode
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset (α → Fin (k+1))) q.mass univ_nonempty
  refine ⟨t,?_⟩
  have h := sum_le_sum (s := (univ : Finset (α → Fin (k+1)))) (fun s hs => ht s hs)
  rw [q.total] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin] at h
  have hp : (0 : ℝ) < (k+1 : ℝ)^Fintype.card α := by positivity
  apply (div_le_iff₀ hp).mpr
  push_cast at h
  dsimp only [q] at h
  nlinarith

theorem iid_mean_product (p : FiniteLaw α) (k : ℕ) (g : α → ℝ) :
    (p.iid k).mean (fun w => ∏ i, g (w i)) = (p.mean g)^k := by
  unfold mean
  change (∑ w : Fin k → α, (∏ i, p.mass (w i))*(∏ i, g (w i))) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : α) => p.mass a*g a)]
  simp

def eventMass (p : FiniteLaw α) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ a, if E a then p.mass a else 0

theorem eventMass_nonneg (p : FiniteLaw α) (E : α → Prop) [DecidablePred E] :
    0 ≤ p.eventMass E :=
  sum_nonneg (fun a _ => by split_ifs <;> positivity [p.nonneg a])

theorem eventMass_mono {β : Type*} [Fintype β] [DecidableEq β]
    (p q : FiniteLaw β) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ b, p.mass b ≤ c*q.mass b) (E : β → Prop) [DecidablePred E] :
    p.eventMass E ≤ c*q.eventMass E := by
  unfold eventMass
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  split_ifs <;> simp_all

theorem eventMass_le_mean_div (p : FiniteLaw α) (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a) (r : ℝ) (hr : 0 < r) :
    p.eventMass (fun a => r ≤ g a) ≤ p.mean g/r := by
  apply (le_div_iff₀ hr).mpr
  unfold eventMass mean
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  by_cases ha : r ≤ g a
  · simpa only [ite_eq_left ha] using mul_le_mul_of_nonneg_left ha (p.nonneg a)
  · simp only [ite_eq_right ha,zero_mul]
    exact mul_nonneg (p.nonneg a) (hg a)

theorem iid_mean_exp_sum (p : FiniteLaw α) (k : ℕ) (g : α → ℝ) (t : ℝ) :
    (p.iid k).mean (fun w => Real.exp (t*∑ i, g (w i))) =
      (p.mean (fun a => Real.exp (t*g a)))^k := by
  simp_rw [mul_sum,Real.exp_sum]
  exact p.iid_mean_product k (fun a => Real.exp (t*g a))

theorem exists_positive_argument_lt {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) : ∃ t, 0 < t ∧ f t < f 0 := by
  have h := hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (h.and h').exists
  refine ⟨t,ht',?_⟩
  simp only [zero_add,smul_eq_mul] at ht
  have hi : 0 < t⁻¹ := inv_pos.mpr ht'
  nlinarith

def typeFibre {k : ℕ} (t : α → Fin (k+1)) : Finset (Fin k → α) :=
  univ.filter fun w => typeCode w = t

def upwardType [PartialOrder α] {k : ℕ} (t : α → Fin (k+1)) : Finset (Fin k → α) := by
  classical
  exact univ.filter fun u => ∃ v, typeCode v = t ∧ v ≤ u

theorem typeFibre_subset_upwardType [PartialOrder α] {k : ℕ} (t : α → Fin (k+1)) :
    typeFibre t ⊆ upwardType t := by
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,⟨w,(mem_filter.mp hw).2,le_rfl⟩⟩

theorem uniform_finset_mass {β : Type*} [Fintype β] [DecidableEq β] (S : Finset β) (hS : Nonempty S) (b : β) :
    letI := hS
    ((uniform S).map (fun a => a.1)).mass b = if b ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  letI := hS
  classical
  rw [map_mass]
  by_cases hb : b ∈ S
  · rw [ite_eq_left hb,sum_eq_single (⟨b,hb⟩ : S)]
    · simp [uniform]
    · intro a _ hne
      have ha : a.1 ≠ b := fun he => hne (Subtype.ext he)
      simp [ha]
    · simp
  · rw [ite_eq_right hb]
    apply sum_eq_zero
    intro a _
    have ha : a.1 ≠ b := fun he => hb (he ▸ a.2)
    simp [ha]

theorem type_probability_eq (p : FiniteLaw α) {k : ℕ} {v : Fin k → α}
    (t : α → Fin (k+1)) (hv : typeCode v = t) :
    ((p.iid k).map typeCode).mass t = (typeFibre t).card * (p.iid k).mass v := by
  calc
    _ = ∑ w ∈ typeFibre t, (p.iid k).mass w := by
      simp only [map_mass,typeFibre,sum_filter]
      apply sum_congr rfl
      intro w _
      by_cases hw : typeCode w = t <;> simp [hw]
    _ = ∑ _w ∈ typeFibre t, (p.iid k).mass v := by
      apply sum_congr rfl
      intro w hw
      exact p.iid_mass_eq_of_type ((mem_filter.mp hw).2.trans hv.symm)
    _ = _ := by simp

theorem uniform_upward_density_le [PartialOrder α] (p : FiniteLaw α)
    (hp : Monotone p.mass) {k : ℕ} (t : α → Fin (k+1))
    (ht : 0 < ((p.iid k).map typeCode).mass t)
    (hU : Nonempty (upwardType t)) (u : Fin k → α) :
    letI := hU
    ((uniform (upwardType t)).map (fun w => w.1)).mass u ≤
      (p.iid k).mass u/((p.iid k).map typeCode).mass t := by
  letI := hU
  classical
  rw [uniform_finset_mass _ hU]
  by_cases hu : u ∈ upwardType t
  · rw [ite_eq_left hu]
    obtain ⟨v,hv,hvu⟩ := (mem_filter.mp hu).2
    have hprod : (p.iid k).mass v ≤ (p.iid k).mass u := by
      change (∏ i, p.mass (v i)) ≤ ∏ i, p.mass (u i)
      exact Finset.prod_le_prod₀ (fun i _ => p.nonneg _) (fun i _ => hp (hvu i))
    have hcard : (typeFibre t).card ≤ (upwardType t).card := card_le_card (typeFibre_subset_upwardType t)
    have hd : ((p.iid k).map typeCode).mass t ≤
        (upwardType t).card * (p.iid k).mass u := by
      rw [p.type_probability_eq t hv]
      exact mul_le_mul (by exact_mod_cast hcard) hprod ((p.iid k).nonneg v) (by positivity)
    have hc : 0 < ((upwardType t).card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨u,hu⟩)
    rw [← one_div]
    apply (div_le_div_iff₀ hc ht).mpr
    simpa only [one_mul,mul_comm] using hd
  · rw [ite_eq_right hu]
    exact div_nonneg ((p.iid k).nonneg u) ht.le

end Frankl.FiniteLaw
