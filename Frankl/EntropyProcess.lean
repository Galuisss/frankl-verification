import Frankl.EntropyCoupling

/-! Finite prefix processes driven by fresh shared signs. -/

noncomputable section

namespace Frankl

open scoped BigOperators
open Finset

abbrev BitWord (n : ℕ) := Fin n → Bool
abbrev TaggedBitWord (n : ℕ) := BitWord n × (BitWord n × BitWord n)

def taggedSuccEquiv (n : ℕ) :
    (TaggedBitWord n × (Bool × (Bool × Bool))) ≃ TaggedBitWord (n+1) where
  toFun z := (Fin.snoc z.1.1 z.2.1,
    (Fin.snoc z.1.2.1 z.2.2.1, Fin.snoc z.1.2.2 z.2.2.2))
  invFun z := ((Fin.init z.1, (Fin.init z.2.1, Fin.init z.2.2)),
    (z.1 (Fin.last n), (z.2.1 (Fin.last n), z.2.2 (Fin.last n))))
  left_inv z := by simp
  right_inv z := by simp

def unionWord {n : ℕ} (z : TaggedBitWord n) : BitWord n := fun j => z.2.1 j && z.2.2 j

def wordSuccEquiv (n : ℕ) : (BitWord n × Bool) ≃ BitWord (n+1) where
  toFun z := Fin.snoc z.1 z.2
  invFun w := (Fin.init w, w (Fin.last n))
  left_inv z := by simp
  right_inv := Fin.snoc_init_self

@[simp] theorem wordSuccEquiv_apply (n : ℕ) (v : BitWord n) (b : Bool) :
    wordSuccEquiv n (v,b) = Fin.snoc v b := rfl

@[simp] theorem wordSuccEquiv_symm_snoc (n : ℕ) (v : BitWord n) (b : Bool) :
    (wordSuccEquiv n).symm (Fin.snoc v b) = (v,b) := by simp [wordSuccEquiv]

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (g : BitWord (n+1) → M) :
    (∑ w, g w) = ∑ v, ∑ b, g (Fin.snoc v b) := by
  rw [← (wordSuccEquiv n).sum_comp, Fintype.sum_prod_type]
  rfl

namespace FiniteLaw

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def jointKernel (p : FiniteLaw α) (k : α → FiniteLaw β) : FiniteLaw (α × β) where
  mass z := p.mass z.1 * (k z.1).mass z.2
  nonneg z := mul_nonneg (p.nonneg _) ((k z.1).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, FiniteLaw.total]

theorem jointKernel_fst (p : FiniteLaw α) (k : α → FiniteLaw β) :
    (p.jointKernel k).map Prod.fst = p := by
  classical
  ext a
  simp [map_mass, jointKernel, Fintype.sum_prod_type, ← mul_sum, FiniteLaw.total]

theorem jointKernel_snd (p : FiniteLaw α) (k : α → FiniteLaw β) :
    (p.jointKernel k).map Prod.snd = p.mix k := by
  classical
  ext b
  simp [map_mass, jointKernel, mix, Fintype.sum_prod_type]

theorem map_jointKernel (p : FiniteLaw α) (k : α → FiniteLaw β) (g : α → β → γ) :
    (p.jointKernel k).map (fun z => (z.1, g z.1 z.2)) =
      p.jointKernel (fun a => (k a).map (g a)) := by
  classical
  ext z
  rcases z with ⟨a,c⟩
  simp only [map_mass, jointKernel, Fintype.sum_prod_type, Prod.mk.injEq]
  calc
    _ = ∑ a', if a' = a then p.mass a' *
        (∑ b, if g a' b = c then (k a').mass b else 0) else 0 := by
      apply sum_congr rfl
      intro a' _
      by_cases ha : a' = a
      · simp only [ha, ite_true, true_and, mul_sum]
        apply sum_congr rfl
        intro b _
        split_ifs <;> simp
      · simp [ha]
    _ = _ := by simp

theorem entropy_jointKernel (p : FiniteLaw α) (k : α → FiniteLaw β) :
    (p.jointKernel k).entropy = p.entropy + ∑ a, p.mass a * (k a).entropy := by
  unfold entropy
  simp only [jointKernel, Fintype.sum_prod_type, Real.negMulLog_mul,
    sum_add_distrib, ← sum_mul, ← mul_sum, FiniteLaw.total, one_mul]

theorem conditionalEntropyOf_jointKernel (p : FiniteLaw α) (k : α → FiniteLaw β) :
    (p.jointKernel k).conditionalEntropyOf Prod.snd Prod.fst =
      ∑ a, p.mass a * (k a).entropy := by
  have he := (p.jointKernel k).entropy_chain_map Prod.snd Prod.fst
  rw [jointKernel_fst] at he
  have hs := (p.jointKernel k).entropy_map_eq_of_leftInverse Prod.swap Prod.swap
    (by intro z; simp)
  change ((p.jointKernel k).map Prod.swap).entropy = _ at hs
  have hj := p.entropy_jointKernel k
  change ((p.jointKernel k).map Prod.swap).entropy = _ at he
  linarith

theorem append_entropy_increment (p : FiniteLaw α) (k : α → FiniteLaw Bool)
    (n : ℕ) (early : α → BitWord n) :
    (p.map early).entropy + (∑ a, p.mass a * (k a).entropy) ≤
      ((p.jointKernel k).map (fun z => (Fin.snoc (early z.1) z.2 : BitWord (n+1)))).entropy := by
  let J := p.jointKernel k
  have ha := J.conditionalEntropyOf_anti Prod.snd Prod.fst early
  rw [conditionalEntropyOf_jointKernel] at ha
  have hc := J.entropy_chain_map Prod.snd (early ∘ Prod.fst)
  have hmap : J.map (early ∘ Prod.fst) = p.map early := by
    rw [← map_map, jointKernel_fst]
  rw [hmap] at hc
  let f : Bool × BitWord n → BitWord (n+1) := fun z => Fin.snoc z.2 z.1
  let g : BitWord (n+1) → Bool × BitWord n := fun w => (w (Fin.last n), Fin.init w)
  have hfg : Function.LeftInverse g f := by intro z; simp [f,g]
  have he := (J.map (fun z => (z.2, (early ∘ Prod.fst) z))).entropy_map_eq_of_leftInverse f g hfg
  rw [map_map] at he
  have hm : f ∘ (fun z : α × Bool => (z.2, (early ∘ Prod.fst) z)) =
      (fun z => (Fin.snoc (early z.1) z.2 : BitWord (n+1))) := rfl
  rw [hm, hc] at he
  rw [he]
  linarith

theorem map_equiv_mass (p : FiniteLaw α) (e : α ≃ β) (b : β) :
    (p.map e).mass b = p.mass (e.symm b) := by
  classical
  rw [map_mass]
  have he (a : α) : e a = b ↔ a = e.symm b := by
    constructor
    · intro h
      exact e.injective (h.trans (e.apply_symm_apply b).symm)
    · intro h
      rw [h, e.apply_symm_apply]
  simp_rw [he]
  simp

def extend {n : ℕ} (p : FiniteLaw (BitWord n)) (k : BitWord n → FiniteLaw Bool) :
    FiniteLaw (BitWord (n+1)) :=
  (p.jointKernel k).map (wordSuccEquiv n)

@[simp] theorem extend_mass_snoc {n : ℕ} (p : FiniteLaw (BitWord n))
    (k : BitWord n → FiniteLaw Bool) (v : BitWord n) (b : Bool) :
    (p.extend k).mass (Fin.snoc v b) = p.mass v * (k v).mass b := by
  rw [extend, map_equiv_mass]
  simp [wordSuccEquiv, jointKernel]

theorem extend_init {n : ℕ} (p : FiniteLaw (BitWord n))
    (k : BitWord n → FiniteLaw Bool) : (p.extend k).map Fin.init = p := by
  rw [extend, map_map]
  have he : Fin.init ∘ (wordSuccEquiv n) = Prod.fst := by funext z; simp [wordSuccEquiv]
  rw [he, jointKernel_fst]

def bitPosterior (p : FiniteLaw α) (X : α → ℕ → Bool) (i : ℕ) (v : BitWord i) : ℝ :=
  ((p.conditionOr (bitPrefix X i) v).map (fun a => X a i)).mass true

theorem bitPosterior_mem (p : FiniteLaw α) (X : α → ℕ → Bool) (i : ℕ) (v : BitWord i) :
    p.bitPosterior X i v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨((p.conditionOr (bitPrefix X i) v).map (fun a => X a i)).nonneg true,
   ((p.conditionOr (bitPrefix X i) v).map (fun a => X a i)).mass_le_one true⟩

theorem bool_eq_bernoulli (p : FiniteLaw Bool) :
    p = bernoulli (p.mass true) (p.nonneg true) (p.mass_le_one true) := by
  ext b
  cases b
  · have he := p.total
    simp only [Fintype.sum_bool] at he
    simp only [bernoulli_false]
    linarith
  · rfl

theorem prefixLaw_succ (p : FiniteLaw α) (X : α → ℕ → Bool) (i : ℕ) :
    p.map (bitPrefix X (i+1)) =
      (p.map (bitPrefix X i)).extend (fun v =>
        bernoulli (p.bitPosterior X i v) (p.bitPosterior_mem X i v).1
          (p.bitPosterior_mem X i v).2) := by
  classical
  ext w
  obtain ⟨⟨v,b⟩,rfl⟩ := (wordSuccEquiv i).surjective w
  rw [show wordSuccEquiv i (v,b) = Fin.snoc v b from rfl, extend_mass_snoc]
  have hm : p.map (bitPrefix X (i+1)) =
      (p.map (fun a => (bitPrefix X i a, X a i))).map (wordSuccEquiv i) := by
    rw [map_map]
    congr 1
    funext a j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [wordSuccEquiv, bitPrefix]
    · simp [wordSuccEquiv, bitPrefix]
  rw [hm, map_equiv_mass]
  rw [wordSuccEquiv_symm_snoc]
  change (p.map (fun a => (bitPrefix X i a, X a i))).mass (v,b) = _
  have hswap : (p.map (fun a => (bitPrefix X i a, X a i))).mass (v,b) =
      (p.map (fun a => (X a i, bitPrefix X i a))).mass (b,v) := by
    simp only [map_mass, Prod.mk.injEq]
    apply sum_congr rfl
    intro a _
    simp only [and_comm]
  rw [hswap]
  rw [← weighted_conditionOr_map_mass]
  have hb := bool_eq_bernoulli ((p.conditionOr (bitPrefix X i) v).map (fun a => X a i))
  rw [hb]
  rfl

/-- The distribution of one row prefix when all signs so far are fixed. -/
def responsePrefixLaw (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) :
    (i : ℕ) → BitWord i → FiniteLaw (BitWord i)
  | 0, _ => p.map (bitPrefix X 0)
  | i+1, signs =>
      (responsePrefixLaw p X f hf i (Fin.init signs)).extend fun v =>
        bernoulli (responseProbability (f i) (p.bitPosterior X i v) (signs (Fin.last i)))
          (responseProbability_mem (hf i) (p.bitPosterior_mem X i v) _).1
          (responseProbability_mem (hf i) (p.bitPosterior_mem X i v) _).2

/-- Independent fair signs, appended one at a time. -/
def signPrefixLaw : (i : ℕ) → FiniteLaw (BitWord i)
  | 0 => uniform (BitWord 0)
  | i+1 => (signPrefixLaw i).extend (fun _ => uniform Bool)

@[simp] theorem responsePrefixLaw_snoc (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ)
    (signs v : BitWord i) (sign b : Bool) :
    (p.responsePrefixLaw X f hf (i+1) (Fin.snoc signs sign)).mass (Fin.snoc v b) =
      (p.responsePrefixLaw X f hf i signs).mass v *
        (bernoulli (responseProbability (f i) (p.bitPosterior X i v) sign)
          (responseProbability_mem (hf i) (p.bitPosterior_mem X i v) sign).1
          (responseProbability_mem (hf i) (p.bitPosterior_mem X i v) sign).2).mass b := by
  simp [responsePrefixLaw]

@[simp] theorem signPrefixLaw_snoc (i : ℕ) (signs : BitWord i) (sign : Bool) :
    (signPrefixLaw (i+1)).mass (Fin.snoc signs sign) =
      (signPrefixLaw i).mass signs * (uniform Bool).mass sign := by
  rw [signPrefixLaw, extend_mass_snoc]

/-- Averaging every fresh sign recovers the original one-row prefix law. -/
theorem responsePrefixLaw_marginal (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    (signPrefixLaw i).mix (p.responsePrefixLaw X f hf i) = p.map (bitPrefix X i) := by
  induction i with
  | zero =>
    ext v
    change (∑ z, (signPrefixLaw 0).mass z * (p.map (bitPrefix X 0)).mass v) = _
    rw [← sum_mul, FiniteLaw.total, one_mul]
  | succ i ih =>
    ext w
    obtain ⟨⟨v,b⟩,rfl⟩ := (wordSuccEquiv i).surjective w
    change (∑ z, (signPrefixLaw (i+1)).mass z *
      (p.responsePrefixLaw X f hf (i+1) z).mass (Fin.snoc v b)) =
      (p.map (bitPrefix X (i+1))).mass (Fin.snoc v b)
    rw [sum_words_succ]
    simp only [signPrefixLaw_snoc, responsePrefixLaw_snoc]
    rw [p.prefixLaw_succ, extend_mass_snoc]
    have hb : ∀ z : BitWord i,
        (∑ s : Bool, ((signPrefixLaw i).mass z * (uniform Bool).mass s) *
          ((p.responsePrefixLaw X f hf i z).mass v *
            (bernoulli (responseProbability (f i) (p.bitPosterior X i v) s)
              (responseProbability_mem (hf i) (p.bitPosterior_mem X i v) s).1
              (responseProbability_mem (hf i) (p.bitPosterior_mem X i v) s).2).mass b)) =
        (signPrefixLaw i).mass z * (p.responsePrefixLaw X f hf i z).mass v *
          (bernoulli (p.bitPosterior X i v) (p.bitPosterior_mem X i v).1
            (p.bitPosterior_mem X i v).2).mass b := by
      intro z
      cases b <;> norm_num [uniform, Fintype.sum_bool, responseProbability, bernoulli]
      <;> ring
    simp_rw [hb]
    rw [← sum_mul]
    have hv := congrArg (fun q : FiniteLaw (BitWord i) => q.mass v) ih
    change (∑ z, (signPrefixLaw i).mass z * (p.responsePrefixLaw X f hf i z).mass v) = _ at hv
    rw [hv]

theorem sum_responsePrefixLaw (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ)
    (g : BitWord i → ℝ) :
    (∑ signs : BitWord i, (signPrefixLaw i).mass signs *
      ∑ a : BitWord i, (p.responsePrefixLaw X f hf i signs).mass a * g a) =
      ∑ a : BitWord i, (p.map (bitPrefix X i)).mass a * g a := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul]
  have he := congrArg (fun q : FiniteLaw (BitWord i) => q.mass a)
    (p.responsePrefixLaw_marginal X f hf i)
  exact congrArg (fun t => t * g a) he

def taggedPrefixLaw (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    FiniteLaw (BitWord i × (BitWord i × BitWord i)) :=
  (signPrefixLaw i).jointKernel fun signs =>
    (p.responsePrefixLaw X f hf i signs).prod (p.responsePrefixLaw X f hf i signs)

theorem taggedPrefixLaw_signs (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    (p.taggedPrefixLaw X f hf i).map Prod.fst = signPrefixLaw i := jointKernel_fst _ _

theorem taggedPrefixLaw_first (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    (p.taggedPrefixLaw X f hf i).map (fun z => z.2.1) = p.map (bitPrefix X i) := by
  have hm : (fun z : BitWord i × (BitWord i × BitWord i) => z.2.1) =
      Prod.fst ∘ Prod.snd := rfl
  rw [hm, ← map_map, taggedPrefixLaw, jointKernel_snd, map_mix]
  simp_rw [map_prod_fst]
  exact p.responsePrefixLaw_marginal X f hf i

theorem taggedPrefixLaw_second (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    (p.taggedPrefixLaw X f hf i).map (fun z => z.2.2) = p.map (bitPrefix X i) := by
  have hm : (fun z : BitWord i × (BitWord i × BitWord i) => z.2.2) =
      Prod.snd ∘ Prod.snd := rfl
  rw [hm, ← map_map, taggedPrefixLaw, jointKernel_snd, map_mix]
  simp_rw [map_prod_snd]
  exact p.responsePrefixLaw_marginal X f hf i

def sharedTransition (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ)
    (z : TaggedBitWord i) : FiniteLaw (Bool × (Bool × Bool)) :=
  (uniform Bool).jointKernel fun sign =>
    (bernoulli (responseProbability (f i) (p.bitPosterior X i z.2.1) sign)
      (responseProbability_mem (hf i) (p.bitPosterior_mem X i z.2.1) sign).1
      (responseProbability_mem (hf i) (p.bitPosterior_mem X i z.2.1) sign).2).prod
    (bernoulli (responseProbability (f i) (p.bitPosterior X i z.2.2) sign)
      (responseProbability_mem (hf i) (p.bitPosterior_mem X i z.2.2) sign).1
      (responseProbability_mem (hf i) (p.bitPosterior_mem X i z.2.2) sign).2)

theorem taggedPrefixLaw_succ (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    p.taggedPrefixLaw X f hf (i+1) =
      ((p.taggedPrefixLaw X f hf i).jointKernel (p.sharedTransition X f hf i)).map
        (taggedSuccEquiv i) := by
  ext z
  obtain ⟨⟨⟨signs,⟨a,b⟩⟩,⟨sign,⟨ba,bb⟩⟩⟩, rfl⟩ := (taggedSuccEquiv i).surjective z
  rw [map_equiv_mass, Equiv.symm_apply_apply]
  change (signPrefixLaw (i+1)).mass (Fin.snoc signs sign) *
    ((p.responsePrefixLaw X f hf (i+1) (Fin.snoc signs sign)).mass (Fin.snoc a ba) *
     (p.responsePrefixLaw X f hf (i+1) (Fin.snoc signs sign)).mass (Fin.snoc b bb)) = _
  simp only [signPrefixLaw_snoc, responsePrefixLaw_snoc]
  change _ = ((signPrefixLaw i).mass signs *
    ((p.responsePrefixLaw X f hf i signs).mass a * (p.responsePrefixLaw X f hf i signs).mass b)) *
      ((uniform Bool).mass sign *
        ((bernoulli _ _ _).mass ba * (bernoulli _ _ _).mass bb))
  ring

theorem sharedTransition_output (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ)
    (z : TaggedBitWord i) :
    (p.sharedTransition X f hf i z).map (fun t => t.2.1 && t.2.2) =
      (sharedSignLaw (f i) (hf i) (p.bitPosterior X i z.2.1) (p.bitPosterior X i z.2.2)
        (p.bitPosterior_mem X i z.2.1) (p.bitPosterior_mem X i z.2.2)).map
          (fun t => t.1 && t.2) := by
  have hm : (fun t : Bool × (Bool × Bool) => t.2.1 && t.2.2) =
      (fun t : Bool × Bool => t.1 && t.2) ∘ Prod.snd := rfl
  rw [hm, ← map_map, sharedTransition, jointKernel_snd]
  rfl

def unionPrefixLaw (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    FiniteLaw (BitWord i) := (p.taggedPrefixLaw X f hf i).map unionWord

theorem unionPrefixLaw_succ (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    p.unionPrefixLaw X f hf (i+1) =
      ((p.taggedPrefixLaw X f hf i).jointKernel (fun z =>
        (p.sharedTransition X f hf i z).map (fun t => t.2.1 && t.2.2))).map
          (fun z => (Fin.snoc (unionWord z.1) z.2 : BitWord (i+1))) := by
  rw [unionPrefixLaw, taggedPrefixLaw_succ, map_map]
  rw [← map_jointKernel]
  rw [map_map]
  congr 1
  funext z j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Function.comp_def, taggedSuccEquiv, unionWord]
  · simp [Function.comp_def, taggedSuccEquiv, unionWord]

def sharedLocalEntropy (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) : ℝ :=
  ∑ z : TaggedBitWord i, (p.taggedPrefixLaw X f hf i).mass z *
    Real.binEntropy (p.bitPosterior X i z.2.1 * p.bitPosterior X i z.2.2 +
      f i (p.bitPosterior X i z.2.1) * f i (p.bitPosterior X i z.2.2))

theorem sharedLocalEntropy_increment (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    (p.unionPrefixLaw X f hf i).entropy + p.sharedLocalEntropy X f hf i ≤
      (p.unionPrefixLaw X f hf (i+1)).entropy := by
  have h := (p.taggedPrefixLaw X f hf i).append_entropy_increment
    (fun z => (p.sharedTransition X f hf i z).map (fun t => t.2.1 && t.2.2)) i unionWord
  rw [← unionPrefixLaw_succ] at h
  simp_rw [sharedTransition_output, sharedSignLaw_union_entropy] at h
  exact h

theorem sharedLocalEntropy_eq (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) :
    p.sharedLocalEntropy X f hf i =
      ∑ signs : BitWord i, (signPrefixLaw i).mass signs *
        ∑ a : BitWord i, ∑ b : BitWord i,
          (p.responsePrefixLaw X f hf i signs).mass a *
          (p.responsePrefixLaw X f hf i signs).mass b *
          Real.binEntropy (p.bitPosterior X i a * p.bitPosterior X i b +
            f i (p.bitPosterior X i a) * f i (p.bitPosterior X i b)) := by
  unfold sharedLocalEntropy taggedPrefixLaw
  simp only [jointKernel, prod, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro signs _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem sum_sharedLocalEntropy_le (p : FiniteLaw α) (X : α → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (n : ℕ) :
    (∑ i ∈ range n, p.sharedLocalEntropy X f hf i) ≤
      (p.unionPrefixLaw X f hf n).entropy := by
  induction n with
  | zero => simp only [sum_range_zero]; exact (p.unionPrefixLaw X f hf 0).entropy_nonneg
  | succ n ih =>
    rw [sum_range_succ]
    have h := p.sharedLocalEntropy_increment X f hf n
    linarith

end FiniteLaw
end Frankl
