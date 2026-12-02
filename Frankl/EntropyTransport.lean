import Frankl.EntropyProcess
import Frankl.EntropyUniform

/-! Transport of finite posterior protocols along deterministic row maps. -/

noncomputable section
namespace Frankl.FiniteLaw

open scoped BigOperators
open Finset

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem map_uniform_equiv [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniform α).map e = uniform β := by
  ext b
  rw [map_equiv_mass]
  simp only [uniform,Fintype.card_congr e]

theorem map_conditionOr (p : FiniteLaw α) (e : α → β) (Y : β → γ) (c : γ) :
    (p.map e).conditionOr Y c = (p.conditionOr (Y ∘ e) c).map e := by
  classical
  have hm : ((p.map e).map Y).mass c = (p.map (Y ∘ e)).mass c := by rw [map_map]
  by_cases hc : (p.map (Y ∘ e)).mass c = 0
  · have hc' : ((p.map e).map Y).mass c = 0 := hm.trans hc
    rw [conditionOr,dite_eq_left hc',conditionOr,dite_eq_left hc]
  · have hc' : ((p.map e).map Y).mass c ≠ 0 := by rwa [hm]
    rw [conditionOr,dite_eq_right hc',conditionOr,dite_eq_right hc]
    ext b
    change (if Y b = c then (p.map e).mass b / ((p.map e).map Y).mass c else 0) =
      ∑ a, if e a = b then (if (Y ∘ e) a = c then p.mass a / (p.map (Y ∘ e)).mass c else 0) else 0
    rw [hm,map_mass]
    by_cases hb : Y b = c
    · rw [ite_eq_left hb,sum_div]
      apply sum_congr rfl
      intro a _
      by_cases ha : e a = b <;> simp [ha,hb,Function.comp_apply]
    · rw [ite_eq_right hb]
      symm
      apply sum_eq_zero
      intro a _
      by_cases ha : e a = b <;> simp [ha,hb,Function.comp_apply]

theorem conditionalEntropyOf_map (p : FiniteLaw α) (e : α → β) (X : β → Bool) (Y : β → γ) :
    (p.map e).conditionalEntropyOf X Y = p.conditionalEntropyOf (X ∘ e) (Y ∘ e) := by
  have h₁ := (p.map e).entropy_chain_map X Y
  have h₂ := p.entropy_chain_map (X ∘ e) (Y ∘ e)
  rw [map_map,map_map] at h₁
  have he : (fun a => (X a,Y a)) ∘ e = (fun a => ((X ∘ e) a,(Y ∘ e) a)) := rfl
  rw [he] at h₁
  linarith

theorem bitPosterior_map (p : FiniteLaw α) (e : α → β) (X : β → ℕ → Bool)
    (i : ℕ) (v : Frankl.BitWord i) :
    (p.map e).bitPosterior X i v = p.bitPosterior (fun a => X (e a)) i v := by
  unfold bitPosterior
  rw [map_conditionOr,map_map]
  rfl

theorem responsePrefixLaw_map (p : FiniteLaw α) (e : α → β) (X : β → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, Frankl.AdmissibleResponse (f i))
    (i : ℕ) (signs : Frankl.BitWord i) :
    (p.map e).responsePrefixLaw X f hf i signs =
      p.responsePrefixLaw (fun a => X (e a)) f hf i signs := by
  induction i with
  | zero => rw [responsePrefixLaw,responsePrefixLaw,map_map]; rfl
  | succ i ih =>
    simp only [responsePrefixLaw,ih,bitPosterior_map]

theorem taggedPrefixLaw_map (p : FiniteLaw α) (e : α → β) (X : β → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, Frankl.AdmissibleResponse (f i)) (i : ℕ) :
    (p.map e).taggedPrefixLaw X f hf i =
      p.taggedPrefixLaw (fun a => X (e a)) f hf i := by
  unfold taggedPrefixLaw
  simp_rw [responsePrefixLaw_map]

theorem sharedLocalEntropy_map (p : FiniteLaw α) (e : α → β) (X : β → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, Frankl.AdmissibleResponse (f i)) (i : ℕ) :
    (p.map e).sharedLocalEntropy X f hf i =
      p.sharedLocalEntropy (fun a => X (e a)) f hf i := by
  unfold sharedLocalEntropy
  simp only [taggedPrefixLaw_map,bitPosterior_map]

end Frankl.FiniteLaw
