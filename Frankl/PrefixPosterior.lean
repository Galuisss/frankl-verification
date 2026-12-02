import Frankl.BudgetFibre

/-! Early and late posteriors on one original finite row space. -/

noncomputable section
namespace Frankl

open scoped BigOperators
open Finset

def wordTake {k i : ℕ} (h : k ≤ i) (w : BitWord i) : BitWord k :=
  fun j => w (Fin.castLE h j)

theorem wordTake_prefix {Ω : Type*} (X : Ω → ℕ → Bool) {k i : ℕ} (h : k ≤ i) :
    wordTake h ∘ bitPrefix X i = bitPrefix X k := rfl

namespace FiniteLaw
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [Fintype Ω]

theorem condition_observation_mass {β : Type*} [Fintype β]
    (p : FiniteLaw Ω) (Y : Ω → β) (v b : β) (hv : (p.map Y).mass v ≠ 0) :
    ((p.conditionOr Y v).map Y).mass b = if b = v then 1 else 0 := by
  classical
  apply mul_left_cancel₀ hv
  rw [p.weighted_conditionOr_map_mass]
  by_cases hb : b = v
  · subst b
    simp only [ite_true,mul_one,map_mass,Prod.mk.injEq,and_self]
  · rw [ite_eq_right hb,mul_zero]
    rw [map_mass]
    apply sum_eq_zero
    intro ω _
    have hn : (Y ω,Y ω) ≠ (b,v) := by
      intro he
      exact hb ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
    simp only [ite_eq_right hn]

theorem entropy_condition_determined {β γ : Type*} [Fintype β] [Fintype γ]
    (p : FiniteLaw Ω) (Y : Ω → β) (v : β) (hv : (p.map Y).mass v ≠ 0)
    (g : β → γ) : ((p.conditionOr Y v).map (g ∘ Y)).entropy = 0 := by
  classical
  rw [← map_map]
  unfold entropy
  apply sum_eq_zero
  intro c _
  have hc : (((p.conditionOr Y v).map Y).map g).mass c = if g v = c then 1 else 0 := by
    rw [map_mass]
    simp_rw [p.condition_observation_mass Y v _ hv]
    trans ∑ b, if b = v then (if g v = c then 1 else 0) else 0
    · apply sum_congr rfl
      intro b _
      by_cases hb : b = v
      · subst b
        simp
      · simp [hb]
    · simp
  rw [hc]
  split_ifs <;> simp

theorem localEntropy_condition_early (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    {k i : ℕ} (hik : i < k) (v : BitWord k) (hv : (p.map (bitPrefix X k)).mass v ≠ 0) :
    (p.conditionOr (bitPrefix X k) v).localEntropy X i = 0 := by
  let g : BitWord k → Bool := fun w => w ⟨i,hik⟩
  have he := p.entropy_condition_determined (bitPrefix X k) v hv g
  have hg : g ∘ bitPrefix X k = (fun ω => X ω i) := rfl
  rw [hg] at he
  exact le_antisymm ((conditionalEntropyOf_le _ _ _).trans_eq he)
    (conditionalEntropyOf_nonneg _ _ _)

def posteriorValue (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) (ω : Ω) : ℝ :=
  p.bitPosterior X i (bitPrefix X i ω)

theorem posteriorValue_mean (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) :
    p.mean (p.posteriorValue X i) = p.bitMean X i := by
  have hs := p.sum_map (bitPrefix X i) (p.bitPosterior X i)
  have hm := p.posterior_mean (fun ω => X ω i) (bitPrefix X i)
  exact hs.symm.trans hm

theorem posteriorValue_moment (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ)
    (B : ℝ → ℝ) :
    (p.map (bitPrefix X i)).mean (fun v => B (p.bitPosterior X i v)) =
      p.mean (fun ω => B (p.posteriorValue X i ω)) :=
  p.sum_map (bitPrefix X i) (fun v => B (p.bitPosterior X i v))

theorem localEntropy_eq_mean (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) :
    p.localEntropy X i = p.mean (fun ω => Real.binEntropy (p.posteriorValue X i ω)) := by
  unfold localEntropy
  rw [conditionalEntropyOf_bool]
  exact p.sum_map (bitPrefix X i) (fun v => Real.binEntropy (p.bitPosterior X i v))

theorem posteriorValue_mem (p : FiniteLaw Ω) (X : Ω → ℕ → Bool) (i : ℕ) (ω : Ω) :
    p.posteriorValue X i ω ∈ Set.Icc (0 : ℝ) 1 := p.bitPosterior_mem X i _

theorem localEntropy_condition_prefix (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    {k i : ℕ} (hki : k ≤ i) (v : BitWord k) (hv : (p.map (bitPrefix X k)).mass v ≠ 0) :
    (p.conditionOr (bitPrefix X k) v).localEntropy X i =
      (p.conditionOr (bitPrefix X k) v).mean
        (fun ω => Real.binEntropy (p.posteriorValue X i ω)) := by
  letI : Nonempty Ω := p.nonempty
  have hm := wordTake_prefix X hki
  have he := p.conditionalEntropyOf_refinement (fun ω => X ω i)
    (bitPrefix X i) (wordTake hki) v (by rwa [hm])
  rw [hm] at he
  exact he

theorem bitMean_condition_prefix (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    {k i : ℕ} (hki : k ≤ i) (v : BitWord k) (hv : (p.map (bitPrefix X k)).mass v ≠ 0) :
    (p.conditionOr (bitPrefix X k) v).bitMean X i =
      (p.conditionOr (bitPrefix X k) v).mean (p.posteriorValue X i) := by
  have hm := wordTake_prefix X hki
  have he := p.posterior_tower (fun ω => X ω i) (bitPrefix X i) (wordTake hki) v
    (by rwa [hm])
  rw [hm] at he
  have hs := (p.conditionOr (bitPrefix X k) v).sum_map (bitPrefix X i)
    (p.bitPosterior X i)
  change _ = ∑ ω, (p.conditionOr (bitPrefix X k) v).mass ω *
    p.bitPosterior X i (bitPrefix X i ω)
  rw [← hs]
  exact he.symm

theorem posteriorValue_condition_prefix (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    {k i : ℕ} (hki : k ≤ i) (v : BitWord k) (hv : (p.map (bitPrefix X k)).mass v ≠ 0)
    (ω : Ω) (hω : (p.conditionOr (bitPrefix X k) v).mass ω ≠ 0) :
    (p.conditionOr (bitPrefix X k) v).posteriorValue X i ω = p.posteriorValue X i ω := by
  letI : Nonempty Ω := p.nonempty
  let r := p.conditionOr (bitPrefix X k) v
  have hz : (r.map (bitPrefix X i)).mass (bitPrefix X i ω) ≠ 0 := by
    intro hzero
    exact hω (r.mass_eq_zero_of_map_mass_zero (bitPrefix X i) (bitPrefix X i ω) hzero ω rfl)
  have hm := wordTake_prefix X hki
  have he := p.conditionOr_refinement (bitPrefix X i) (wordTake hki) v (bitPrefix X i ω)
    (by rwa [hm]) (by rwa [hm])
  rw [hm] at he
  unfold posteriorValue bitPosterior
  rw [he]

theorem posterior_moment_condition_prefix (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    {k i : ℕ} (hki : k ≤ i) (v : BitWord k) (hv : (p.map (bitPrefix X k)).mass v ≠ 0)
    (B : ℝ → ℝ) :
    (p.conditionOr (bitPrefix X k) v).mean
      (fun ω => B ((p.conditionOr (bitPrefix X k) v).posteriorValue X i ω)) =
      (p.conditionOr (bitPrefix X k) v).mean (fun ω => B (p.posteriorValue X i ω)) := by
  unfold mean
  apply sum_congr rfl
  intro ω _
  dsimp only
  by_cases hω : (p.conditionOr (bitPrefix X k) v).mass ω = 0
  · simp only [hω,zero_mul]
  · rw [p.posteriorValue_condition_prefix X hki v hv ω hω]

end FiniteLaw
end Frankl
