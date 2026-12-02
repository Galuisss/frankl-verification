import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Finite Shannon entropy, with real-valued probabilities and natural logarithms. -/

namespace Frankl

open scoped BigOperators
open Finset

structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace FiniteLaw

attribute [local instance] Classical.propDecidable

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[ext] theorem ext {p q : FiniteLaw α} (h : p.mass = q.mass) : p = q := by
  cases p
  cases q
  congr

noncomputable def entropy (p : FiniteLaw α) : ℝ := ∑ a, Real.negMulLog (p.mass a)

theorem mass_le_one (p : FiniteLaw α) (a : α) : p.mass a ≤ 1 := by
  rw [← p.total]
  exact single_le_sum (fun b _ => p.nonneg b) (mem_univ a)

theorem entropy_nonneg (p : FiniteLaw α) : 0 ≤ p.entropy :=
  sum_nonneg fun a _ => Real.negMulLog_nonneg (p.nonneg a) (p.mass_le_one a)

noncomputable def map (p : FiniteLaw α) (f : α → β) : FiniteLaw β := by
  classical
  refine ⟨fun b => ∑ a, if f a = b then p.mass a else 0, ?_, ?_⟩
  · intro b
    exact sum_nonneg fun a _ => by split_ifs <;> positivity [p.nonneg a]
  · rw [sum_comm]
    simpa using p.total

theorem map_mass (p : FiniteLaw α) (f : α → β) (b : β) :
    (p.map f).mass b = ∑ a, if f a = b then p.mass a else 0 := rfl

theorem nonempty (p : FiniteLaw α) : Nonempty α := by
  by_contra h
  haveI : IsEmpty α := not_nonempty_iff.mp h
  simpa using p.total

theorem map_congr_of_mass (p : FiniteLaw α) (f g : α → β)
    (h : ∀ a, p.mass a ≠ 0 → f a = g a) : p.map f = p.map g := by
  classical
  ext b
  simp only [map_mass]
  apply sum_congr rfl
  intro a _
  by_cases ha : p.mass a = 0
  · simp [ha]
  · rw [h a ha]

theorem exists_preimage_of_map_mass_ne_zero (p : FiniteLaw α) (f : α → β) (b : β)
    (hb : (p.map f).mass b ≠ 0) : ∃ a, f a = b := by
  classical
  by_contra h
  have hzero : (p.map f).mass b = 0 := by
    rw [map_mass]
    apply sum_eq_zero
    intro a _
    exact if_neg (fun ha => h ⟨a,ha⟩)
  exact hb hzero

theorem sum_map (p : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    ∑ b, (p.map f).mass b * g b = ∑ a, p.mass a * g (f a) := by
  classical
  simp only [map_mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp

@[simp] theorem map_id (p : FiniteLaw α) : p.map id = p := by
  classical
  apply ext
  funext a
  simp [map_mass]

theorem map_map (p : FiniteLaw α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  classical
  apply FiniteLaw.ext
  funext c
  change (∑ b, if g b = c then (p.map f).mass b else 0) = _
  calc
    _ = ∑ b, (p.map f).mass b * (if g b = c then 1 else 0) := by
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp
    _ = ∑ a, p.mass a * (if g (f a) = c then 1 else 0) := p.sum_map f _
    _ = _ := by
      simp only [map_mass, Function.comp_apply]
      apply sum_congr rfl
      intro a _
      split_ifs <;> simp

theorem entropy_le_log_card (p : FiniteLaw α) :
    p.entropy ≤ Real.log (Fintype.card α) := by
  have hcard : (0 : ℝ) < Fintype.card α := by
    by_contra! h
    have hc : Fintype.card α = 0 := by exact_mod_cast le_antisymm h (by positivity)
    haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp hc
    simpa using p.total
  have hn : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard
  have h := Real.concaveOn_negMulLog.le_map_sum
    (t := (univ : Finset α)) (w := fun _ => (Fintype.card α : ℝ)⁻¹)
    (p := p.mass) (fun _ _ => inv_nonneg.mpr hcard.le)
    (by simp [hn]) (fun a _ => p.nonneg a)
  simp only [smul_eq_mul, ← mul_sum, p.total, mul_one] at h
  have hc := (mul_le_mul_of_nonneg_left h hcard.le)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul] at hc
  simpa [entropy, Real.negMulLog, Real.log_inv, hn] using hc

noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  mass _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

@[simp] theorem entropy_uniform [Nonempty α] :
    (uniform α).entropy = Real.log (Fintype.card α) := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [entropy, uniform, Real.negMulLog, Real.log_inv, hn]

/-- Unnormalized conditional law. A zero-mass event contributes the zero vector. -/
noncomputable def condMass (p : FiniteLaw α) (Y : α → β) (b : β) (a : α) : ℝ :=
  if Y a = b then p.mass a / (p.map Y).mass b else 0

theorem condMass_nonneg (p : FiniteLaw α) (Y : α → β) (b : β) (a : α) :
    0 ≤ p.condMass Y b a := by
  classical
  unfold condMass
  split_ifs
  · exact div_nonneg (p.nonneg a) ((p.map Y).nonneg b)
  · rfl

theorem mass_eq_zero_of_map_mass_zero (p : FiniteLaw α) (Y : α → β) (b : β)
    (hb : (p.map Y).mass b = 0) (a : α) (ha : Y a = b) : p.mass a = 0 := by
  classical
  have h : p.mass a ≤ (p.map Y).mass b := by
    rw [map_mass]
    simpa [ha] using single_le_sum
      (s := (univ : Finset α)) (f := fun a => if Y a = b then p.mass a else 0)
      (fun a _ => by split_ifs <;> positivity [p.nonneg a]) (mem_univ a)
  exact le_antisymm (by simpa [hb] using h) (p.nonneg a)

theorem condMass_total (p : FiniteLaw α) (Y : α → β) (b : β)
    (hb : (p.map Y).mass b ≠ 0) : ∑ a, p.condMass Y b a = 1 := by
  classical
  calc
    _ = ∑ a, (if Y a = b then p.mass a else 0) / (p.map Y).mass b := by
      apply sum_congr rfl
      intro a _
      simp [condMass, ite_div]
    _ = 1 := by rw [← sum_div, ← map_mass, div_self hb]

theorem map_mul_condMass (p : FiniteLaw α) (Y : α → β) (b : β) (a : α) :
    (p.map Y).mass b * p.condMass Y b a = if Y a = b then p.mass a else 0 := by
  classical
  unfold condMass
  split_ifs with ha
  · by_cases hb : (p.map Y).mass b = 0
    · simp [hb, p.mass_eq_zero_of_map_mass_zero Y b hb a ha]
    · exact mul_div_cancel₀ _ hb
  · simp

/-- Entropy of the remaining outcome after exposing a finite-valued observation. -/
noncomputable def condEntropy (p : FiniteLaw α) (Y : α → β) : ℝ :=
  ∑ b, (p.map Y).mass b * ∑ a, Real.negMulLog (p.condMass Y b a)

theorem entropy_chain (p : FiniteLaw α) (Y : α → β) :
    p.entropy = (p.map Y).entropy + p.condEntropy Y := by
  classical
  have h (b : β) :
      ∑ a, Real.negMulLog (if Y a = b then p.mass a else 0) =
        Real.negMulLog ((p.map Y).mass b) +
          (p.map Y).mass b * ∑ a, Real.negMulLog (p.condMass Y b a) := by
    by_cases hb : (p.map Y).mass b = 0
    · have hzero (a : α) : (if Y a = b then p.mass a else 0) = 0 := by
        split_ifs with ha
        · exact p.mass_eq_zero_of_map_mass_zero Y b hb a ha
        · rfl
      simp [hb, hzero]
    · conv_lhs => arg 2; ext a; rw [← p.map_mul_condMass Y b a]
      simp only [Real.negMulLog_mul, sum_add_distrib,
        ← sum_mul, ← mul_sum, p.condMass_total Y b hb, one_mul]
  have he : p.entropy = ∑ b, ∑ a, Real.negMulLog (if Y a = b then p.mass a else 0) := by
    rw [sum_comm]
    simp only [apply_ite Real.negMulLog, Real.negMulLog_zero]
    simp [entropy]
  rw [he]
  simp_rw [h]
  rw [sum_add_distrib]
  rfl

theorem condEntropy_nonneg (p : FiniteLaw α) (Y : α → β) : 0 ≤ p.condEntropy Y := by
  classical
  apply sum_nonneg
  intro b _
  by_cases hb : (p.map Y).mass b = 0
  · simp [hb]
  · apply mul_nonneg ((p.map Y).nonneg b)
    apply sum_nonneg
    intro a _
    exact Real.negMulLog_nonneg (p.condMass_nonneg Y b a)
      (by
        rw [← p.condMass_total Y b hb]
        exact single_le_sum (fun a _ => p.condMass_nonneg Y b a) (mem_univ a))

theorem entropy_map_le (p : FiniteLaw α) (Y : α → β) :
    (p.map Y).entropy ≤ p.entropy := by
  rw [p.entropy_chain Y]
  exact le_add_of_nonneg_right (p.condEntropy_nonneg Y)

theorem entropy_map_eq_of_leftInverse (p : FiniteLaw α) (f : α → β) (g : β → α)
    (h : Function.LeftInverse g f) : (p.map f).entropy = p.entropy := by
  apply le_antisymm (p.entropy_map_le f)
  have he : g ∘ f = id := funext h
  have hp := (p.map f).entropy_map_le g
  rw [map_map, he, map_id] at hp
  exact hp

theorem entropy_map_eq_of_injective (p : FiniteLaw α) (f : α → β)
    (hf : Function.Injective f) : (p.map f).entropy = p.entropy := by
  haveI : Nonempty α := p.nonempty
  exact p.entropy_map_eq_of_leftInverse f (Function.invFun f) (Function.leftInverse_invFun hf)

/-- A support represented by a finite type caps the entropy by its cardinality. -/
theorem entropy_map_le_log_card_of_range [Nonempty β] (p : FiniteLaw α)
    (out : α → γ) (encode : β → γ)
    (h : ∀ a, p.mass a ≠ 0 → ∃ b, encode b = out a) :
    (p.map out).entropy ≤ Real.log (Fintype.card β) := by
  let decode : α → β := fun a => Function.invFun encode (out a)
  have he : p.map (encode ∘ decode) = p.map out :=
    p.map_congr_of_mass _ _ (fun a ha => Function.invFun_eq (h a ha))
  have hm := (p.map decode).entropy_map_le encode
  rw [map_map, he] at hm
  exact hm.trans (p.map decode).entropy_le_log_card

theorem condEntropy_le_entropy (p : FiniteLaw α) (Y : α → β) :
    p.condEntropy Y ≤ p.entropy := by
  rw [p.entropy_chain Y]
  exact le_add_of_nonneg_left (p.map Y).entropy_nonneg

theorem condEntropy_anti (p : FiniteLaw α) (Y : α → β) (f : β → γ) :
    p.condEntropy Y ≤ p.condEntropy (f ∘ Y) := by
  have h := (p.map Y).entropy_map_le f
  rw [map_map] at h
  have hY := p.entropy_chain Y
  have hfY := p.entropy_chain (f ∘ Y)
  linarith

noncomputable def mix (w : FiniteLaw β) (p : β → FiniteLaw α) : FiniteLaw α where
  mass a := ∑ b, w.mass b * (p b).mass a
  nonneg a := sum_nonneg fun b _ => mul_nonneg (w.nonneg b) ((p b).nonneg a)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, FiniteLaw.total, mul_one]

theorem entropy_mix_ge (w : FiniteLaw β) (p : β → FiniteLaw α) :
    ∑ b, w.mass b * (p b).entropy ≤ (w.mix p).entropy := by
  unfold entropy
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  exact Real.concaveOn_negMulLog.le_map_sum (fun b _ => w.nonneg b) w.total
    (fun b _ => (p b).nonneg a)

/-- A conditional law on an event of nonzero probability. -/
noncomputable def condition (p : FiniteLaw α) (Y : α → β) (b : β)
    (hb : (p.map Y).mass b ≠ 0) : FiniteLaw α where
  mass := p.condMass Y b
  nonneg := p.condMass_nonneg Y b
  total := p.condMass_total Y b hb

/-- Conditioning on a zero-probability event uses the original law. -/
noncomputable def conditionOr (p : FiniteLaw α) (Y : α → β) (b : β) : FiniteLaw α :=
  if hb : (p.map Y).mass b = 0 then p else p.condition Y b hb

theorem weighted_conditionOr_mass (p : FiniteLaw α) (Y : α → β) (b : β) (a : α) :
    (p.map Y).mass b * (p.conditionOr Y b).mass a =
      if Y a = b then p.mass a else 0 := by
  classical
  by_cases hb : (p.map Y).mass b = 0
  · rw [conditionOr, dif_pos hb]
    by_cases ha : Y a = b
    · simp [hb, ha, p.mass_eq_zero_of_map_mass_zero Y b hb a ha]
    · simp [hb, ha]
  · rw [conditionOr, dif_neg hb]
    exact p.map_mul_condMass Y b a

theorem mix_conditionOr (p : FiniteLaw α) (Y : α → β) :
    (p.map Y).mix (p.conditionOr Y) = p := by
  classical
  ext a
  simp [mix, p.weighted_conditionOr_mass]

theorem sum_conditionOr (p : FiniteLaw α) (Y : α → β) (g : α → ℝ) :
    (∑ b, (p.map Y).mass b * ∑ a, (p.conditionOr Y b).mass a * g a) =
      ∑ a, p.mass a * g a := by
  classical
  simp_rw [mul_sum, ← mul_assoc, p.weighted_conditionOr_mass, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem condEntropy_eq_sum (p : FiniteLaw α) (Y : α → β) :
    p.condEntropy Y = ∑ b, (p.map Y).mass b * (p.conditionOr Y b).entropy := by
  apply sum_congr rfl
  intro b _
  unfold conditionOr
  split_ifs with hb
  · simp [hb]
  · rfl

theorem average_conditional_entropy_map_le (p : FiniteLaw α) (Y : α → β)
    (X : α → γ) :
    ∑ b, (p.map Y).mass b * ((p.conditionOr Y b).map X).entropy ≤
      (p.map X).entropy := by
  have h := (p.map Y).entropy_mix_ge (fun b => (p.conditionOr Y b).map X)
  have hm : (p.map Y).mix (fun b => (p.conditionOr Y b).map X) = p.map X := by
    classical
    ext c
    change (∑ b, (p.map Y).mass b *
      (∑ a, if X a = c then (p.conditionOr Y b).mass a else 0)) =
      ∑ a, if X a = c then p.mass a else 0
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases ha : X a = c
    · simp only [ha, ite_true]
      simp_rw [p.weighted_conditionOr_mass]
      simp
    · simp [ha]
  rw [hm] at h
  exact h

theorem map_mix (w : FiniteLaw β) (p : β → FiniteLaw α) (X : α → γ) :
    (w.mix p).map X = w.mix (fun b => (p b).map X) := by
  classical
  ext c
  change (∑ a, if X a = c then ∑ b, w.mass b * (p b).mass a else 0) =
    ∑ b, w.mass b * ∑ a, if X a = c then (p b).mass a else 0
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp

noncomputable def conditionalEntropyOf (p : FiniteLaw α) (X : α → γ) (Y : α → β) : ℝ :=
  ∑ b, (p.map Y).mass b * ((p.conditionOr Y b).map X).entropy

theorem weighted_conditionOr_map_mass (p : FiniteLaw α) (Y : α → β) (b : β)
    (X : α → γ) (c : γ) :
    (p.map Y).mass b * ((p.conditionOr Y b).map X).mass c =
      (p.map (fun a => (X a, Y a))).mass (c, b) := by
  classical
  rw [map_mass (p.conditionOr Y b), map_mass p (fun a => (X a, Y a))]
  simp only [Prod.mk.injEq]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases h : X a = c
  · simp only [h, ite_true, Prod.mk.injEq, true_and]
    exact p.weighted_conditionOr_mass Y b a
  · simp [h]

theorem entropy_chain_map (p : FiniteLaw α) (X : α → γ) (Y : α → β) :
    (p.map (fun a => (X a, Y a))).entropy =
      (p.map Y).entropy + p.conditionalEntropyOf X Y := by
  classical
  unfold entropy conditionalEntropyOf
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [← p.weighted_conditionOr_map_mass Y _ X _, Real.negMulLog_mul]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, FiniteLaw.total, one_mul]
  rfl

theorem conditionalEntropyOf_nonneg (p : FiniteLaw α) (X : α → γ) (Y : α → β) :
    0 ≤ p.conditionalEntropyOf X Y :=
  sum_nonneg fun b _ => mul_nonneg ((p.map Y).nonneg b)
    (((p.conditionOr Y b).map X).entropy_nonneg)

theorem conditionalEntropyOf_le (p : FiniteLaw α) (X : α → γ) (Y : α → β) :
    p.conditionalEntropyOf X Y ≤ (p.map X).entropy :=
  p.average_conditional_entropy_map_le Y X

theorem conditionalEntropyOf_id (p : FiniteLaw α) (Y : α → β) :
    p.conditionalEntropyOf id Y = p.condEntropy Y := by
  simp only [conditionalEntropyOf, map_id, ← condEntropy_eq_sum]

theorem weighted_refinement_mass (p : FiniteLaw α) (Y : α → β) (f : β → γ)
    (c : γ) (b : β) :
    (p.map (f ∘ Y)).mass c * ((p.conditionOr (f ∘ Y) c).map Y).mass b =
      if f b = c then (p.map Y).mass b else 0 := by
  classical
  rw [p.weighted_conditionOr_map_mass]
  simp only [map_mass, Function.comp_apply, Prod.mk.injEq]
  by_cases h : f b = c
  · simp only [h, ite_true]
    apply sum_congr rfl
    intro a _
    by_cases ha : Y a = b <;> simp [ha, h]
  · simp only [h, ite_false]
    apply sum_eq_zero
    intro a _
    by_cases ha : Y a = b <;> simp [ha, h]

theorem refinement_mix (p : FiniteLaw α) (Y : α → β) (f : β → γ) (c : γ)
    (hc : (p.map (f ∘ Y)).mass c ≠ 0) :
    ((p.conditionOr (f ∘ Y) c).map Y).mix (p.conditionOr Y) =
      p.conditionOr (f ∘ Y) c := by
  classical
  ext a
  apply (mul_left_cancel₀ hc)
  change (p.map (f ∘ Y)).mass c *
    (∑ b, ((p.conditionOr (f ∘ Y) c).map Y).mass b * (p.conditionOr Y b).mass a) = _
  rw [mul_sum]
  simp_rw [← mul_assoc, p.weighted_refinement_mass]
  simp_rw [ite_mul, zero_mul, p.weighted_conditionOr_mass]
  trans ∑ b, if Y a = b then (if f (Y a) = c then p.mass a else 0) else 0
  · apply sum_congr rfl
    intro b _
    by_cases hab : Y a = b
    · subst b
      simp
    · simp [hab]
  · simp [Function.comp_apply]

/-- The early posterior is the conditional mean of the later posterior. -/
theorem posterior_tower (p : FiniteLaw α) (X : α → Bool) (Y : α → β)
    (f : β → γ) (c : γ) (hc : (p.map (f ∘ Y)).mass c ≠ 0) :
    (∑ b, ((p.conditionOr (f ∘ Y) c).map Y).mass b *
      ((p.conditionOr Y b).map X).mass true) =
      ((p.conditionOr (f ∘ Y) c).map X).mass true := by
  have he := congrArg (fun q : FiniteLaw α => q.map X) (p.refinement_mix Y f c hc)
  rw [map_mix] at he
  exact congrArg (fun q : FiniteLaw Bool => q.mass true) he

theorem posterior_mean (p : FiniteLaw α) (X : α → Bool) (Y : α → β) :
    (∑ b, (p.map Y).mass b * ((p.conditionOr Y b).map X).mass true) =
      (p.map X).mass true := by
  have he := congrArg (fun q : FiniteLaw α => q.map X) (p.mix_conditionOr Y)
  rw [map_mix] at he
  exact congrArg (fun q : FiniteLaw Bool => q.mass true) he

theorem conditionalEntropyOf_anti (p : FiniteLaw α) (X : α → γ) (Y : α → β)
    {δ : Type*} [Fintype δ] (f : β → δ) :
    p.conditionalEntropyOf X Y ≤ p.conditionalEntropyOf X (f ∘ Y) := by
  classical
  have h (c : δ) :
      (p.map (f ∘ Y)).mass c *
        ∑ b, ((p.conditionOr (f ∘ Y) c).map Y).mass b *
          ((p.conditionOr Y b).map X).entropy ≤
      (p.map (f ∘ Y)).mass c * ((p.conditionOr (f ∘ Y) c).map X).entropy := by
    by_cases hc : (p.map (f ∘ Y)).mass c = 0
    · simp [hc]
    · have he := ((p.conditionOr (f ∘ Y) c).map Y).entropy_mix_ge
          (fun b => (p.conditionOr Y b).map X)
      rw [← map_mix, p.refinement_mix Y f c hc] at he
      exact mul_le_mul_of_nonneg_left he ((p.map (f ∘ Y)).nonneg c)
  have hs := sum_le_sum (s := (univ : Finset δ)) (fun c _ => h c)
  simp only [mul_sum] at hs
  rw [sum_comm] at hs
  have he (b : β) :
      ∑ c, (p.map (f ∘ Y)).mass c *
        (((p.conditionOr (f ∘ Y) c).map Y).mass b * ((p.conditionOr Y b).map X).entropy) =
      (p.map Y).mass b * ((p.conditionOr Y b).map X).entropy := by
    simp_rw [← mul_assoc, p.weighted_refinement_mass]
    simp [ite_mul]
  simp_rw [he] at hs
  exact hs

theorem entropy_bool (p : FiniteLaw Bool) :
    p.entropy = Real.binEntropy (p.mass true) := by
  have ht := p.total
  rw [Fintype.sum_bool] at ht
  rw [entropy, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  congr 1
  congr 1
  linarith

theorem conditionalEntropyOf_bool (p : FiniteLaw α) (X : α → Bool) (Y : α → β) :
    p.conditionalEntropyOf X Y = ∑ b, (p.map Y).mass b *
      Real.binEntropy (((p.conditionOr Y b).map X).mass true) := by
  unfold conditionalEntropyOf
  simp_rw [entropy_bool]

end FiniteLaw

/-- The first `i` bits of a sequence. -/
def bitPrefix {Ω : Type*} (X : Ω → ℕ → Bool) (i : ℕ) (ω : Ω) : Fin i → Bool :=
  fun j => X ω j

namespace FiniteLaw

variable {α : Type*} [Fintype α]

theorem entropy_bitPrefix_succ (p : FiniteLaw α) (X : α → ℕ → Bool) (i : ℕ) :
    (p.map (bitPrefix X (i + 1))).entropy =
      (p.map (bitPrefix X i)).entropy +
        p.conditionalEntropyOf (fun a => X a i) (bitPrefix X i) := by
  let f : Bool × (Fin i → Bool) → (Fin (i + 1) → Bool) := fun z => Fin.snoc z.2 z.1
  let g : (Fin (i + 1) → Bool) → Bool × (Fin i → Bool) :=
    fun z => (z (Fin.last i), Fin.init z)
  have hfg : Function.LeftInverse g f := by
    intro z
    simp [f, g]
  have hm : f ∘ (fun a => (X a i, bitPrefix X i a)) = bitPrefix X (i + 1) := by
    funext a j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [f, bitPrefix]
    · simp [f, bitPrefix]
  have he := (p.map (fun a => (X a i, bitPrefix X i a))).entropy_map_eq_of_leftInverse f g hfg
  rw [map_map, hm] at he
  rw [he, p.entropy_chain_map]

theorem entropy_bitPrefix_zero (p : FiniteLaw α) (X : α → ℕ → Bool) :
    (p.map (bitPrefix X 0)).entropy = 0 := by
  apply le_antisymm
  · simpa using (p.map (bitPrefix X 0)).entropy_le_log_card
  · exact (p.map (bitPrefix X 0)).entropy_nonneg

theorem entropy_bit_chain (p : FiniteLaw α) (X : α → ℕ → Bool) (n : ℕ) :
    (p.map (bitPrefix X n)).entropy =
      ∑ i ∈ range n, p.conditionalEntropyOf (fun a => X a i) (bitPrefix X i) := by
  induction n with
  | zero => simp [p.entropy_bitPrefix_zero]
  | succ n ih => rw [p.entropy_bitPrefix_succ, sum_range_succ, ih]

/-- Local output entropies conditioned on a history refining the output prefix are
bounded in sum by the entropy of the complete output vector. -/
theorem sum_conditionalEntropyOf_le (p : FiniteLaw α) (X : α → ℕ → Bool) (n : ℕ)
    {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)] (history : (i : ℕ) → α → Ω i)
    (decode : (i : ℕ) → Ω i → Fin i → Bool)
    (hdecode : ∀ i a, decode i (history i a) = bitPrefix X i a) :
    (∑ i ∈ range n, p.conditionalEntropyOf (fun a => X a i) (history i)) ≤
      (p.map (bitPrefix X n)).entropy := by
  rw [p.entropy_bit_chain]
  apply sum_le_sum
  intro i _
  have he : decode i ∘ history i = bitPrefix X i := funext (hdecode i)
  have h := p.conditionalEntropyOf_anti (fun a => X a i) (history i) (decode i)
  rwa [he] at h

end FiniteLaw
end Frankl
