import Frankl.EntropyFinite

/-! Uniform finite laws conditioned on a trace. -/

noncomputable section
namespace Frankl.FiniteLaw

open scoped BigOperators
open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

attribute [local instance] Classical.propDecidable

theorem uniform_map_mass (Y : α → β) (b : β) :
    ((uniform α).map Y).mass b = (Fintype.card {a // Y a = b} : ℝ) /
      (Fintype.card α : ℝ) := by
  classical
  simp only [map_mass, uniform]
  rw [← sum_filter]
  simp [Fintype.card_subtype, div_eq_mul_inv]

theorem uniform_subtype_map_mass (Y : α → β) (b : β)
    (hb : Nonempty {a // Y a = b}) (a : α) :
    letI := hb
    ((uniform {a // Y a = b}).map (fun z => z.1)).mass a =
      if Y a = b then (Fintype.card {a // Y a = b} : ℝ)⁻¹ else 0 := by
  letI := hb
  classical
  rw [map_mass]
  by_cases ha : Y a = b
  · rw [ite_eq_left ha]
    rw [sum_eq_single (⟨a,ha⟩ : {a // Y a = b})]
    · simp [uniform]
    · intro a' _ hne
      have hval : a'.1 ≠ a := fun h => hne (Subtype.ext h)
      simp [hval]
    · simp
  · rw [ite_eq_right ha]
    apply sum_eq_zero
    intro a' _
    have hval : a'.1 ≠ a := by intro he; exact ha (he ▸ a'.2)
    simp [hval]

theorem uniform_condition (Y : α → β) (b : β) (hb : Nonempty {a // Y a = b}) :
    letI := hb
    (uniform α).conditionOr Y b =
      (uniform {a // Y a = b}).map (fun z => z.1) := by
  letI := hb
  classical
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card {a // Y a = b} : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : ((uniform α).map Y).mass b ≠ 0 := by rw [uniform_map_mass]; exact div_ne_zero hm hn
  ext a
  rw [uniform_subtype_map_mass Y b hb a]
  rw [conditionOr, dite_eq_right hp]
  change (if Y a = b then (Fintype.card α : ℝ)⁻¹ /
    ((uniform α).map Y).mass b else 0) = _
  rw [uniform_map_mass]
  split_ifs <;> try rfl
  field_simp

theorem entropy_uniform_condition (Y : α → β) (b : β)
    (hb : Nonempty {a // Y a = b}) :
    ((uniform α).conditionOr Y b).entropy = Real.log (Fintype.card {a // Y a = b}) := by
  letI := hb
  rw [uniform_condition Y b hb]
  rw [entropy_map_eq_of_injective _ _ Subtype.val_injective, entropy_uniform]

theorem conditionOr_refinement (p : FiniteLaw α) (Y : α → β)
    {γ : Type*} [Fintype γ] (f : β → γ) (c : γ) (b : β)
    (hc : (p.map (f ∘ Y)).mass c ≠ 0)
    (hb : ((p.conditionOr (f ∘ Y) c).map Y).mass b ≠ 0) :
    (p.conditionOr (f ∘ Y) c).conditionOr Y b = p.conditionOr Y b := by
  classical
  let r := p.conditionOr (f ∘ Y) c
  have he := p.weighted_refinement_mass Y f c b
  have hfb : f b = c := by
    by_contra h
    rw [ite_eq_right h] at he
    exact mul_ne_zero hc hb he
  rw [ite_eq_left hfb] at he
  have hp : (p.map Y).mass b ≠ 0 := by rw [← he]; exact mul_ne_zero hc hb
  ext a
  apply mul_left_cancel₀ hp
  rw [p.weighted_conditionOr_mass]
  rw [← he, mul_assoc, r.weighted_conditionOr_mass]
  by_cases ha : Y a = b
  · simp only [ha,ite_true]
    rw [p.weighted_conditionOr_mass]
    simp [Function.comp_apply,ha,hfb]
  · simp [ha]

/-- After a coarse event is fixed, the later posterior is unchanged on every
later trace of positive conditional probability. -/
theorem conditionalEntropyOf_refinement (p : FiniteLaw α) (X : α → Bool) (Y : α → β)
    {γ : Type*} [Fintype γ] (f : β → γ) (c : γ)
    (hc : (p.map (f ∘ Y)).mass c ≠ 0) :
    (p.conditionOr (f ∘ Y) c).conditionalEntropyOf X Y =
      ∑ a, (p.conditionOr (f ∘ Y) c).mass a *
        Real.binEntropy (((p.conditionOr Y (Y a)).map X).mass true) := by
  let r := p.conditionOr (f ∘ Y) c
  rw [conditionalEntropyOf_bool]
  rw [← r.sum_map Y (fun b => Real.binEntropy (((p.conditionOr Y b).map X).mass true))]
  apply sum_congr rfl
  intro b _
  by_cases hb : (r.map Y).mass b = 0
  · have hz : ((p.conditionOr (f ∘ Y) c).map Y).mass b = 0 := hb
    simp only [hz,hb,zero_mul]
  · rw [p.conditionOr_refinement Y f c b hc hb]

end Frankl.FiniteLaw
