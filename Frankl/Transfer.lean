import Frankl.Kernel
import Frankl.Moments

namespace Frankl
open FiniteLaw Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Expectation over two conditionally independent draws from one finite law. -/
noncomputable def pairMean (p : FiniteLaw α) (D : α → α → ℝ) : ℝ :=
  p.mean fun i => p.mean (D i)

theorem mean_hasSum (p : FiniteLaw α) {f : α → ℕ → ℝ} {S : α → ℝ}
    (h : ∀ i, HasSum (f i) (S i)) : HasSum (fun n => p.mean fun i => f i n) (p.mean S) :=
  hasSum_sum fun i _ => (h i).mul_left (p.mass i)

theorem pairMean_mono (p : FiniteLaw α) {f g : α → α → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pairMean p f ≤ pairMean p g := p.mean_mono fun i => p.mean_mono (h i)

theorem pairMean_product (p : FiniteLaw α) (f g : α → ℝ) :
    pairMean p (fun i j => f i*g j) = p.mean f * p.mean g := by
  unfold pairMean
  simp only [mean_smul]
  simp only [mean, sum_mul, mul_assoc]

theorem deficit_energy (p : FiniteLaw α) (X : α → ℝ) (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => kernelWeight n * (p.mean fun i => kernelFeature n (X i))^2)
      (pairMean p fun i j => deficit (X i) (X j)) := by
  apply (mean_hasSum p fun i => mean_hasSum p fun j => hasSum_deficit (hx i) (hx j)).congr_fun
  intro n
  change _ = pairMean p _
  rw [pairMean_product]
  simp only [mean_smul, sq, mul_assoc]

theorem deficit_mix_le (w : FiniteLaw β) (p : β → FiniteLaw α) (X : α → ℝ)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) :
    (pairMean (w.mix p) fun i j => deficit (X i) (X j)) ≤
      w.mean (fun b => pairMean (p b) fun i j => deficit (X i) (X j)) := by
  apply hasSum_le _ (deficit_energy _ X hx) (mean_hasSum w fun b => deficit_energy (p b) X hx)
  intro n
  rw [mean_mix, mean_smul]
  exact mul_le_mul_of_nonneg_left (w.sq_mean_le_mean_sq _) (kernelWeight_pos n).le

theorem deficit_as_cost (p : FiniteLaw α) (X : α → ℝ) :
    (pairMean p fun i j => deficit (X i) (X j)) =
      2 * p.mean X * p.mean (fun i => Real.binEntropy (X i)) -
        pairMean p (fun i j => Real.binEntropy (X i * X j)) := by
  unfold deficit pairMean
  simp only [mean_sub, mean_add, mean_smul]
  simp_rw [show ∀ i j, X j * Real.binEntropy (X i) = Real.binEntropy (X i) * X j by intros; ring]
  simp only [mean_smul]
  simp_rw [mul_comm (X _) (p.mean _), mul_comm (Real.binEntropy _) (p.mean X)]
  simp only [mean_smul]
  ring

/-- The pointwise arc minorant transfers to the squared mean amplitude for every
finite mixture of independent pairs. Here X is the single-row absence posterior. -/
theorem transfer_minorant (w : FiniteLaw β) (p : β → FiniteLaw α) (X : α → ℝ)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) (q : ℝ) (B : α → ℝ) (V : α → α → ℝ)
    (h : ∀ i j, B i * B j ≤ q * V i j - deficit (X i) (X j)) :
    ((w.mix p).mean B)^2 ≤
      (pairMean (w.mix p) fun i j => Real.binEntropy (X i * X j)) +
        q * w.mean (fun b => pairMean (p b) V) -
          2 * (w.mix p).mean X * (w.mix p).mean (fun i => Real.binEntropy (X i)) := by
  have H (b) : ((p b).mean B)^2 ≤ q * pairMean (p b) V -
      pairMean (p b) (fun i j => deficit (X i) (X j)) := by
    have h' := pairMean_mono (p b) h
    rw [pairMean_product] at h'
    simpa only [sq, pairMean, mean_sub, mean_smul] using h'
  have h₁ := w.mean_mono H
  simp only [mean_sub, mean_smul] at h₁
  have h₂ := w.sq_mean_le_mean_sq (fun b => (p b).mean B)
  have h₃ := deficit_mix_le w p X hx
  rw [deficit_as_cost] at h₃
  rw [mean_mix]
  linarith

end Frankl
