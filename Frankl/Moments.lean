import Frankl.EntropyFinite

open Finset
namespace Frankl.FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def mean (p : FiniteLaw α) (X : α → ℝ) : ℝ := ∑ a, p.mass a * X a

theorem mean_mono (p : FiniteLaw α) {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    p.mean f ≤ p.mean g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

@[simp] theorem mean_const (p : FiniteLaw α) (v : ℝ) : p.mean (fun _ => v) = v := by
  simp [mean, ← sum_mul, total]

@[simp] theorem mean_add (p : FiniteLaw α) (f g : α → ℝ) :
    p.mean (fun i => f i + g i) = p.mean f + p.mean g := by simp [mean, mul_add, sum_add_distrib]

@[simp] theorem mean_sub (p : FiniteLaw α) (f g : α → ℝ) :
    p.mean (fun i => f i - g i) = p.mean f - p.mean g := by simp [mean, mul_sub, sum_sub_distrib]

@[simp] theorem mean_smul (p : FiniteLaw α) (v : ℝ) (f : α → ℝ) :
    p.mean (fun i => v * f i) = v * p.mean f := by
  simp [mean, mul_left_comm, mul_sum]

theorem mean_nonneg (p : FiniteLaw α) {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ p.mean f :=
  sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (h i)

theorem mean_mix (w : FiniteLaw β) (p : β → FiniteLaw α) (f : α → ℝ) :
    (w.mix p).mean f = w.mean (fun b => (p b).mean f) := by
  simp only [mean, mix, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem mean_cauchy (p : FiniteLaw α) {r f g : α → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hr : ∀ i, r i ^ 2 ≤ f i * g i) :
    (p.mean r)^2 ≤ p.mean f * p.mean g := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
  · exact fun i _ => mul_nonneg (p.nonneg i) (hf i)
  · exact fun i _ => mul_nonneg (p.nonneg i) (hg i)
  · intro i _
    calc (p.mass i * r i)^2 = (p.mass i)^2 * (r i)^2 := mul_pow ..
         _ ≤ (p.mass i)^2 * (f i*g i) := mul_le_mul_of_nonneg_left (hr _) (sq_nonneg _)
         _ = _ := by ring

theorem sq_mean_le_mean_sq (p : FiniteLaw α) (f : α → ℝ) :
    (p.mean f)^2 ≤ p.mean (fun i => f i ^ 2) := by
  simpa using p.mean_cauchy (r := f) (f := fun _ => 1) (g := fun i => f i^2)
    (fun _ => by norm_num) (fun _ => sq_nonneg _) (fun _ => by simp)

theorem mean_condition (p : FiniteLaw α) (Y : α → β) (f : α → ℝ) :
    (p.map Y).mean (fun b => (p.conditionOr Y b).mean f) = p.mean f := by
  rw [← mean_mix, mix_conditionOr]

theorem mean_cond_mul (p : FiniteLaw α) (Y : α → β) (u : β → ℝ) (f : α → ℝ) :
    (p.map Y).mean (fun b => u b * (p.conditionOr Y b).mean f) =
      p.mean (fun i => u (Y i) * f i) := by
  classical
  simp only [mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ b, ((p.map Y).mass b * (p.conditionOr Y b).mass i) * (u b * f i) := by
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by simp [weighted_conditionOr_mass, ite_mul]

/-- Clipping the conditional moment, with an arbitrary nonnegative cost h. -/
theorem clipped_moment {K : ℝ} (hK : 0 ≤ K) (p : FiniteLaw α) (Y : α → β) (X h : α → ℝ)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) (hh : ∀ i, 0 ≤ h i) :
    (p.mean (fun i => min (Real.sqrt (X i * h i)) (K * h i)))^2 ≤
      (1 - p.mean X + K^2 * p.mean h) *
      p.mean (fun i => (p.conditionOr Y (Y i)).mean X * h i) := by
  let row := p.conditionOr Y
  let w := p.map Y
  let T := fun i => min (X i) (K^2 * h i)
  let B := fun i => min (Real.sqrt (X i * h i)) (K * h i)
  let a := fun y => (row y).mean X
  let t := fun y => (row y).mean T
  let e := fun y => (row y).mean h
  have ht (i) : 0 ≤ T i := le_min (hx i).1 (mul_nonneg (sq_nonneg _) (hh i))
  have hb (i) : 0 ≤ B i := le_min (Real.sqrt_nonneg _) (mul_nonneg hK (hh i))
  have hsq (i) : B i ^ 2 ≤ T i * h i := by
    rw [show T i * h i = min (X i*h i) ((K^2*h i)*h i) by
      dsimp [T]; exact min_mul_of_nonneg _ _ (hh i)]
    apply le_min
    · calc B i ^ 2 ≤ (Real.sqrt (X i*h i))^2 := pow_le_pow_left₀ (hb i) (min_le_left ..) 2
           _ = _ := Real.sq_sqrt (mul_nonneg (hx i).1 (hh i))
    · calc B i ^ 2 ≤ (K*h i)^2 := pow_le_pow_left₀ (hb i) (min_le_right ..) 2
           _ = _ := by ring
  have ha (y) : a y ≤ 1 := by
    simpa [a] using (row y).mean_mono (f := X) (g := fun _ => 1) fun i => (hx i).2
  have hta (y) : t y ≤ a y := (row y).mean_mono fun _ => min_le_left ..
  have ht0 (y) : 0 ≤ t y := (row y).mean_nonneg ht
  have he (y) : 0 ≤ e y := (row y).mean_nonneg hh
  have hx0 (y) : 0 ≤ a y := (ht0 y).trans (hta y)
  have hprod (y) : (row y |>.mean B)^2 ≤ (1-a y+t y)*(a y*e y) := by
    calc _ ≤ t y * e y := (row y).mean_cauchy ht hh hsq
         _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha y))
           (sub_nonneg.mpr (hta y))) (he y)]
  have H := w.mean_cauchy (r := fun y => (row y).mean B)
    (f := fun y => 1 - a y + t y) (g := fun y => a y * e y)
    (fun y => by linarith [ha y, ht0 y]) (fun y => mul_nonneg (hx0 y) (he y)) hprod
  have htK : p.mean T ≤ K^2 * p.mean h := by
    simpa using p.mean_mono (f := T) (g := fun i => K^2*h i) fun i => min_le_right ..
  dsimp only [w, a, e, row, t] at H
  simp only [mean_add, mean_sub, mean_const, mean_condition, mean_cond_mul] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right (by linarith)
  exact p.mean_nonneg fun i => mul_nonneg (hx0 (Y i)) (hh i)

end Frankl.FiniteLaw
