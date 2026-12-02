import Frankl.EntropyFinite

/-! Independent rows and one-step shared-sign couplings. -/

noncomputable section

namespace Frankl

open scoped BigOperators
open Finset

namespace FiniteLaw

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def prod (p : FiniteLaw α) (q : FiniteLaw β) : FiniteLaw (α × β) where
  mass z := p.mass z.1 * q.mass z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, p.total, q.total]

theorem map_prod (p : FiniteLaw α) (q : FiniteLaw β) (X : α → γ) (Y : β → δ) :
    (p.prod q).map (fun z => (X z.1, Y z.2)) = (p.map X).prod (q.map Y) := by
  classical
  ext z
  rcases z with ⟨c, d⟩
  simp only [map_mass, prod, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases ha : X a = c <;> by_cases hb : Y b = d <;> simp [ha, hb]

theorem map_prod_fst (p : FiniteLaw α) (q : FiniteLaw β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a
  simp [map_mass, prod, Fintype.sum_prod_type, ← mul_sum, q.total]

theorem map_prod_snd (p : FiniteLaw α) (q : FiniteLaw β) :
    (p.prod q).map Prod.snd = q := by
  classical
  ext b
  simp [map_mass, prod, Fintype.sum_prod_type, ← sum_mul, p.total]

def bernoulli (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : FiniteLaw Bool where
  mass b := if b then x else 1 - x
  nonneg b := by cases b <;> simp <;> linarith
  total := by simp [Fintype.sum_bool]

@[simp] theorem bernoulli_true (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (bernoulli x hx₀ hx₁).mass true = x := rfl

@[simp] theorem bernoulli_false (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (bernoulli x hx₀ hx₁).mass false = 1 - x := rfl

@[simp] theorem entropy_bernoulli (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (bernoulli x hx₀ hx₁).entropy = Real.binEntropy x := by rw [entropy_bool]; rfl

theorem map_and_bernoulli (x y : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    ((bernoulli x hx₀ hx₁).prod (bernoulli y hy₀ hy₁)).map
      (fun z => z.1 && z.2) =
      bernoulli (x * y) (mul_nonneg hx₀ hy₀)
        (by nlinarith) := by
  classical
  ext b
  cases b <;> simp [map_mass, prod, bernoulli, Fintype.sum_prod_type, Fintype.sum_bool]
  <;> ring

theorem prod_conditionOr (p : FiniteLaw α) (q : FiniteLaw β) (X : α → γ) (Y : β → δ)
    (c : γ) (d : δ) (hc : (p.map X).mass c ≠ 0) (hd : (q.map Y).mass d ≠ 0) :
    (p.prod q).conditionOr (fun z => (X z.1, Y z.2)) (c, d) =
      (p.conditionOr X c).prod (q.conditionOr Y d) := by
  classical
  have hpq : ((p.prod q).map (fun z => (X z.1, Y z.2))).mass (c,d) =
      (p.map X).mass c * (q.map Y).mass d := by rw [map_prod]; rfl
  ext z
  rcases z with ⟨a,b⟩
  apply mul_left_cancel₀ (mul_ne_zero hc hd)
  rw [← hpq, weighted_conditionOr_mass]
  rw [hpq]
  change _ = (p.map X).mass c * (q.map Y).mass d *
    ((p.conditionOr X c).mass a * (q.conditionOr Y d).mass b)
  rw [show (p.map X).mass c * (q.map Y).mass d *
      ((p.conditionOr X c).mass a * (q.conditionOr Y d).mass b) =
      ((p.map X).mass c * (p.conditionOr X c).mass a) *
        ((q.map Y).mass d * (q.conditionOr Y d).mass b) by ring]
  rw [weighted_conditionOr_mass, weighted_conditionOr_mass]
  simp only [prod, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem independent_and_conditionalEntropy (p : FiniteLaw α) (q : FiniteLaw β)
    (X : α → Bool) (Y : β → Bool) (S : α → γ) (T : β → δ) :
    (p.prod q).conditionalEntropyOf (fun z => X z.1 && Y z.2)
      (fun z => (S z.1, T z.2)) =
      ∑ c, ∑ d, (p.map S).mass c * (q.map T).mass d *
        Real.binEntropy ((((p.conditionOr S c).map X).mass true) *
          (((q.conditionOr T d).map Y).mass true)) := by
  classical
  unfold conditionalEntropyOf
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  rw [map_prod]
  change (p.map S).mass c * (q.map T).mass d * _ = _
  by_cases hc : (p.map S).mass c = 0
  · simp [hc]
  by_cases hd : (q.map T).mass d = 0
  · simp [hd]
  rw [prod_conditionOr p q S T c d hc hd]
  have hmap : (fun z : α × β => X z.1 && Y z.2) =
      (fun z : Bool × Bool => z.1 && z.2) ∘ (fun z => (X z.1, Y z.2)) := rfl
  rw [hmap, ← map_map, map_prod]
  let px := (p.conditionOr S c).map X
  let py := (q.conditionOr T d).map Y
  have htrue : ((px.prod py).map (fun z => z.1 && z.2)).mass true =
      px.mass true * py.mass true := by
    simp [map_mass, prod, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [entropy_bool, htrue]

end FiniteLaw

/-- The response permits both sign choices as Bernoulli probabilities. -/
def AdmissibleResponse (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x)

theorem response_probability_bounds {f : ℝ → ℝ} (hf : AdmissibleResponse f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ x + f x ∧ x + f x ≤ 1 ∧ 0 ≤ x - f x ∧ x - f x ≤ 1 := by
  obtain ⟨hf₀, hf₁⟩ := hf x hx
  have hfx := le_trans hf₁ (min_le_left _ _)
  have hf1 := le_trans hf₁ (min_le_right _ _)
  exact ⟨by linarith [hx.1], by linarith, by linarith, by linarith [hx.2]⟩

/-- One fair shared sign preserves each transition and adds `f(x) f(y)`
to the probability of joint absence. -/
theorem shared_sign_transition (x y fx fy : ℝ) :
    ((x + fx) + (x - fx)) / 2 = x ∧
    ((y + fy) + (y - fy)) / 2 = y ∧
    ((x + fx) * (y + fy) + (x - fx) * (y - fy)) / 2 = x * y + fx * fy := by
  exact ⟨by ring, by ring, by ring⟩

namespace FiniteLaw

def responseProbability (f : ℝ → ℝ) (x : ℝ) (sign : Bool) : ℝ :=
  if sign then x + f x else x - f x

theorem responseProbability_mem {f : ℝ → ℝ} (hf : AdmissibleResponse f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (sign : Bool) :
    responseProbability f x sign ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := response_probability_bounds hf hx
  cases sign <;> simp only [responseProbability, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨h₃,h₄⟩
  · exact ⟨h₁,h₂⟩

/-- A fair sign is shared; the two bits are independent conditional on that sign. -/
def sharedSignLaw (f : ℝ → ℝ) (hf : AdmissibleResponse f)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    FiniteLaw (Bool × Bool) :=
  (uniform Bool).mix fun sign =>
    (bernoulli (responseProbability f x sign)
      (responseProbability_mem hf hx sign).1 (responseProbability_mem hf hx sign).2).prod
    (bernoulli (responseProbability f y sign)
      (responseProbability_mem hf hy sign).1 (responseProbability_mem hf hy sign).2)

theorem sharedSignLaw_fst (f : ℝ → ℝ) (hf : AdmissibleResponse f)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (sharedSignLaw f hf x y hx hy).map Prod.fst = bernoulli x hx.1 hx.2 := by
  rw [sharedSignLaw, map_mix]
  simp_rw [map_prod_fst]
  ext b
  cases b <;> norm_num [mix, uniform, responseProbability, bernoulli, Fintype.sum_bool]
  <;> ring

theorem sharedSignLaw_snd (f : ℝ → ℝ) (hf : AdmissibleResponse f)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (sharedSignLaw f hf x y hx hy).map Prod.snd = bernoulli y hy.1 hy.2 := by
  rw [sharedSignLaw, map_mix]
  simp_rw [map_prod_snd]
  ext b
  cases b <;> norm_num [mix, uniform, responseProbability, bernoulli, Fintype.sum_bool]
  <;> ring

theorem sharedSignLaw_joint_absence (f : ℝ → ℝ) (hf : AdmissibleResponse f)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (sharedSignLaw f hf x y hx hy).mass (true,true) = x*y + f x*f y := by
  norm_num [sharedSignLaw, mix, uniform, responseProbability, prod, bernoulli,
    Fintype.sum_bool]
  ring

theorem sharedSignLaw_union_entropy (f : ℝ → ℝ) (hf : AdmissibleResponse f)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((sharedSignLaw f hf x y hx hy).map (fun z => z.1 && z.2)).entropy =
      Real.binEntropy (x*y + f x*f y) := by
  rw [entropy_bool]
  have h : ((sharedSignLaw f hf x y hx hy).map (fun z => z.1 && z.2)).mass true =
      (sharedSignLaw f hf x y hx hy).mass (true,true) := by
    simp [map_mass, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [h, sharedSignLaw_joint_absence]

end FiniteLaw

end Frankl
