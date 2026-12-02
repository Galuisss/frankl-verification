import Frankl.TwoBitDerivative

/-! Strong one-dimensional convexity and the four-cell reciprocal bound. -/

noncomputable section

namespace Frankl

open Real Set

/-- A twice differentiable function with curvature at least 16 and zero initial value
    and slope lies above 8x² along the whole segment from zero. -/
theorem lower_quadratic_of_curvature (f f' f'' : ℝ → ℝ) (δ : ℝ)
    (hf : ∀ x ∈ Icc (min 0 δ) (max 0 δ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (min 0 δ) (max 0 δ), HasDerivAt f' (f'' x) x)
    (hcurv : ∀ x ∈ Icc (min 0 δ) (max 0 δ), 16 ≤ f'' x)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) : 8 * δ ^ 2 ≤ f δ := by
  let g := fun x => f x - 8 * x ^ 2
  let D := fun x => f' x - 16 * x
  let S := Icc (min 0 δ) (max 0 δ)
  have h0 : (0 : ℝ) ∈ S := ⟨min_le_left _ _, le_max_left _ _⟩
  have hδ : δ ∈ S := ⟨min_le_right _ _, le_max_right _ _⟩
  have hD (x) (hx : x ∈ S) : HasDerivAt D (f'' x - 16) x := by
    have h := (hf' x hx).sub ((hasDerivAt_id x).const_mul 16)
    convert h using 1
    · rfl
    · ring
  have hg (x) (hx : x ∈ S) : HasDerivAt g (D x) x := by
    have h := (hf x hx).sub (((hasDerivAt_id x).pow 2).const_mul 8)
    convert h using 1
    · rfl
    · simp only [id_eq]
      dsimp [D]
      ring
  have hD0 : D 0 = 0 := by simp [D, hf'0]
  have hm : MonotoneOn D S := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    exact sub_nonneg.mpr (hcurv x (interior_subset hx))
  have hg0 : g 0 = 0 := by simp [g, hf0]
  by_cases hδ0 : 0 ≤ δ
  · have hgmono : MonotoneOn g S := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
        (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
      intro x hx
      have hx' : x ∈ S := interior_subset hx
      have hx0 : 0 ≤ x := by simpa only [S, min_eq_left hδ0] using hx'.1
      have h := hm h0 hx' hx0
      rwa [hD0] at h
    have h := hgmono h0 hδ hδ0
    rw [hg0] at h
    dsimp [g] at h
    linarith
  · have hδ0 : δ ≤ 0 := le_of_lt (lt_of_not_ge hδ0)
    have hganti : AntitoneOn g S := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
      intro x hx
      have hx' : x ∈ S := interior_subset hx
      have hx0 : x ≤ 0 := by simpa only [S, max_eq_left hδ0] using hx'.2
      have h := hm hx' h0 hx0
      rwa [hD0] at h
    have h := hganti hδ h0 hδ0
    rw [hg0] at h
    dsimp [g] at h
    linarith

theorem four_div_add_le_reciprocals {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 / (a + b) ≤ 1 / a + 1 / b := by
  apply (div_le_iff₀ (add_pos ha hb)).2
  have heq : (1 / a + 1 / b) * (a + b) - 4 = (a - b) ^ 2 / (a * b) := by
    field_simp
    ring
  have h := div_nonneg (sq_nonneg (a - b)) (mul_nonneg ha.le hb.le)
  rw [← heq] at h
  linarith

theorem four_reciprocals_ge_sixteen {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hsum : a + b + c + d = 1) :
    16 ≤ 1 / a + 1 / b + 1 / c + 1 / d := by
  have h1 := four_div_add_le_reciprocals ha hb
  have h2 := four_div_add_le_reciprocals hc hd
  have h3 := four_div_add_le_reciprocals (add_pos ha hb) (add_pos hc hd)
  rw [show (a + b) + (c + d) = 1 by linarith, div_one] at h3
  simp only [div_eq_mul_inv, one_mul] at h1 h2 h3 ⊢
  linarith only [h1, h2, h3]

end Frankl
