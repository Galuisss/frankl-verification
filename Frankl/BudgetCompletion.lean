import Frankl.PrefixPosterior

/-! Completion counts and entropy budgets after a fixed prefix. -/

noncomputable section
namespace Frankl.FiniteLaw

attribute [local instance] Classical.propDecidable

open Finset
open scoped BigOperators

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def traceGain (P R : FiniteLaw α) : ℝ :=
  ∑ z, (P.mass z-R.mass z)*Real.log (P.mass z)

theorem traceGain_map_equiv (P R : FiniteLaw α) (e : α ≃ β) :
    traceGain (P.map e) (R.map e) = traceGain P R := by
  unfold traceGain
  simp only [map_equiv_mass]
  exact Equiv.sum_comp e.symm (fun z : α => (P.mass z-R.mass z)*Real.log (P.mass z))

theorem conditionalEntropyOf_le_condEntropy (p : FiniteLaw α) (X : α → γ) (Y : α → β) :
    p.conditionalEntropyOf X Y ≤ p.condEntropy Y := by
  rw [condEntropy_eq_sum]
  apply sum_le_sum
  intro b _
  exact mul_le_mul_of_nonneg_left ((p.conditionOr Y b).entropy_map_le X) ((p.map Y).nonneg b)

theorem entropy_condition_le_log_fibre (p : FiniteLaw α) (Y : α → β) (b : β)
    (hb : (p.map Y).mass b ≠ 0) :
    (p.conditionOr Y b).entropy ≤ Real.log (Fintype.card {a // Y a = b}) := by
  classical
  obtain ⟨a,ha⟩ := p.exists_preimage_of_map_mass_ne_zero Y b hb
  haveI : Nonempty {a // Y a = b} := ⟨⟨a,ha⟩⟩
  have hrange (a : α) (hpa : (p.conditionOr Y b).mass a ≠ 0) :
      ∃ q : {a // Y a = b}, q.1 = a := by
    have hy : Y a = b := by
      by_contra h
      have he := p.weighted_conditionOr_mass Y b a
      rw [ite_eq_right h] at he
      exact mul_ne_zero hb hpa he
    exact ⟨⟨a,hy⟩,rfl⟩
  have h := (p.conditionOr Y b).entropy_map_le_log_card_of_range id Subtype.val hrange
  rwa [map_id] at h

/-- An output trace has no more completions than the corresponding input fibre. -/
theorem condEntropy_le_log_fibres (p : FiniteLaw α) (Y : α → β) :
    p.condEntropy Y ≤ ∑ b, (p.map Y).mass b*Real.log (Fintype.card {a // Y a = b}) := by
  classical
  rw [condEntropy_eq_sum]
  apply sum_le_sum
  intro b _
  by_cases hb : (p.map Y).mass b = 0
  · simp only [hb,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (p.entropy_condition_le_log_fibre Y b hb) ((p.map Y).nonneg b)

theorem mapped_completion_entropy_bound (p : FiniteLaw α) (X : α → γ) (trace : γ → β) :
    (p.map X).entropy-(p.map (trace ∘ X)).entropy ≤
      ∑ b, (p.map (trace ∘ X)).mass b*Real.log (Fintype.card {a // trace (X a) = b}) := by
  have hchain := p.entropy_chain_map X (trace ∘ X)
  have he : (p.map (fun a => (X a,(trace ∘ X) a))).entropy = (p.map X).entropy := by
    have hm : (fun a => (X a,(trace ∘ X) a)) = (fun c => (c,trace c)) ∘ X := rfl
    rw [hm,← map_map]
    exact (p.map X).entropy_map_eq_of_leftInverse (fun c => (c,trace c)) Prod.fst (fun _ => rfl)
  rw [he] at hchain
  have hcap := (p.conditionalEntropyOf_le_condEntropy X (trace ∘ X)).trans
    (p.condEntropy_le_log_fibres (trace ∘ X))
  simp only [← Nat.card_eq_fintype_card,Function.comp_apply] at hcap ⊢
  linarith

theorem localEntropy_truncated (p : FiniteLaw α) (X : α → ℕ → Bool) {k n : ℕ} (hkn : k ≤ n) :
    (∑ i ∈ Ico k n, p.localEntropy X i) =
      (p.map (Frankl.bitPrefix X n)).entropy-(p.map (Frankl.bitPrefix X k)).entropy := by
  have he (i : ℕ) : p.localEntropy X i =
      (p.map (Frankl.bitPrefix X (i+1))).entropy-(p.map (Frankl.bitPrefix X i)).entropy := by
    have h := p.entropy_bitPrefix_succ X i
    change (p.map (Frankl.bitPrefix X (i+1))).entropy =
      (p.map (Frankl.bitPrefix X i)).entropy+p.localEntropy X i at h
    linarith
  simp_rw [he]
  exact sum_Ico_sub (fun j => (p.map (Frankl.bitPrefix X j)).entropy) hkn

theorem sharedLocalEntropy_truncated (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, Frankl.AdmissibleResponse (f i)) {k n : ℕ} (hkn : k ≤ n) :
    (∑ i ∈ Ico k n, p.sharedLocalEntropy X f hf i) ≤
      (p.unionPrefixLaw X f hf n).entropy-(p.unionPrefixLaw X f hf k).entropy := by
  calc
    _ ≤ ∑ i ∈ Ico k n, ((p.unionPrefixLaw X f hf (i+1)).entropy-
        (p.unionPrefixLaw X f hf i).entropy) := by
      apply sum_le_sum
      intro i _
      have h := p.sharedLocalEntropy_increment X f hf i
      linarith
    _ = _ := sum_Ico_sub (fun j => (p.unionPrefixLaw X f hf j).entropy) hkn

theorem unionPrefixLaw_init (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, Frankl.AdmissibleResponse (f i)) (i : ℕ) :
    (p.unionPrefixLaw X f hf (i+1)).map Fin.init = p.unionPrefixLaw X f hf i := by
  rw [unionPrefixLaw_succ,map_map]
  have he : Fin.init ∘ (fun z : Frankl.TaggedBitWord i × Bool =>
      (Fin.snoc (Frankl.unionWord z.1) z.2 : Frankl.BitWord (i+1))) =
      Frankl.unionWord ∘ Prod.fst := by funext z; simp
  rw [he,← map_map,jointKernel_fst]
  rfl

theorem unionPrefixLaw_take (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, Frankl.AdmissibleResponse (f i)) {k n : ℕ} (hkn : k ≤ n) :
    (p.unionPrefixLaw X f hf n).map (Frankl.wordTake hkn) = p.unionPrefixLaw X f hf k := by
  induction n,hkn using Nat.le_induction with
  | base =>
    have he : Frankl.wordTake (le_refl k) = (id : Frankl.BitWord k → Frankl.BitWord k) := by
      funext w j
      rfl
    rw [he,map_id]
  | succ n hkn ih =>
    have he : Frankl.wordTake (Nat.le_succ_of_le hkn) = Frankl.wordTake hkn ∘ Fin.init := by
      funext w j
      rfl
    rw [he,← map_map,unionPrefixLaw_init,ih]

theorem exists_law_map_of_range [Nonempty β] (p : FiniteLaw α) (out : α → γ) (encode : β → γ)
    (h : ∀ a, p.mass a ≠ 0 → ∃ b, encode b = out a) :
    ∃ q : FiniteLaw β, q.map encode = p.map out := by
  let decode := fun a => Function.invFun encode (out a)
  refine ⟨p.map decode,?_⟩
  rw [map_map]
  exact p.map_congr_of_mass _ _ (fun a ha => Function.invFun_eq (h a ha))

end Frankl.FiniteLaw
