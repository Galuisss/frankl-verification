import Frankl.EntropyFinite

/-! Finite martingale accounting for two observations of a bit. -/

noncomputable section

namespace Frankl

open scoped BigOperators
open Finset

/-- Interpolation of the two node inequalities, including the martingale term. -/
theorem two_node_interpolation (a₀ a₁ F₀ F₁ k₀ k₁ m v x hx Nx : ℝ)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (h₀ : Nx ≤ (a₀ - m) * hx - F₀ - k₀ * (x - a₀))
    (h₁ : Nx ≤ (a₁ - m) * hx - F₁ - k₁ * (x - a₁)) :
    (1-v) * F₀ + v * F₁ + v * (1-v) * (a₁-a₀) * (k₀-k₁) + Nx +
      ((1-v)*k₀ + v*k₁) * (x - ((1-v)*a₀ + v*a₁)) ≤
        (((1-v)*a₀ + v*a₁) - m) * hx := by
  have h := add_le_add
    (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hv₁))
    (mul_le_mul_of_nonneg_left h₁ hv₀)
  nlinarith only [h]

namespace FiniteLaw

attribute [local instance] Classical.propDecidable

variable {α β : Type*} [Fintype α] [Fintype β]

/-- An unnormalized conditional-mean identity is convenient at zero-mass traces. -/
theorem conditional_mean_annihilates (p : FiniteLaw α) (Y : α → β)
    (x : α → ℝ) (a k : β → ℝ)
    (hmean : ∀ b, (∑ ω, if Y ω = b then p.mass ω * x ω else 0) =
      (p.map Y).mass b * a b) :
    (∑ ω, p.mass ω * (k (Y ω) * (x ω - a (Y ω)))) = 0 := by
  classical
  have hz (b : β) :
      (∑ ω, (if Y ω = b then p.mass ω else 0) * (x ω - a b)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    have hm : (∑ ω, (if Y ω = b then p.mass ω else 0) * x ω) =
        ∑ ω, if Y ω = b then p.mass ω * x ω else 0 := by
      apply sum_congr rfl
      intro ω _
      split_ifs <;> simp
    rw [hm, hmean, ← map_mass]
    ring
  calc
    _ = ∑ b, ∑ ω, (if Y ω = b then p.mass ω else 0) *
        (k b * (x ω - a b)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      simp only [ite_mul, zero_mul]
      simp
    _ = ∑ b, k b * (∑ ω, (if Y ω = b then p.mass ω else 0) * (x ω - a b)) := by
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro ω _
      ring
    _ = 0 := by simp only [hz, mul_zero, sum_const_zero]

/-- A pointwise affine certificate gives the two-observation inequality after
the late posterior is averaged over every early trace. -/
theorem two_observation_bound (p : FiniteLaw α) (Y : α → β)
    (x : α → ℝ) (a : β → ℝ) (m : ℝ) (E N k : ℝ → ℝ)
    (hmean : ∀ b, (∑ ω, if Y ω = b then p.mass ω * x ω else 0) =
      (p.map Y).mass b * a b)
    (hcertificate : ∀ ω,
      E (a (Y ω)) + N (x ω) + k (a (Y ω)) * (x ω - a (Y ω)) ≤
        (a (Y ω) - m) * Real.binEntropy (x ω)) :
    (∑ b, (p.map Y).mass b * E (a b)) + (∑ ω, p.mass ω * N (x ω)) ≤
      ∑ ω, p.mass ω * ((a (Y ω) - m) * Real.binEntropy (x ω)) := by
  have h := sum_le_sum (s := (univ : Finset α)) (fun ω _ =>
    mul_le_mul_of_nonneg_left (hcertificate ω) (p.nonneg ω))
  simp only [mul_add, sum_add_distrib] at h
  have hz := p.conditional_mean_annihilates Y x a (fun b => k (a b)) hmean
  rw [hz, add_zero] at h
  rw [← p.sum_map Y (fun b => E (a b))] at h
  exact h

end FiniteLaw
end Frankl
