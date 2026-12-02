import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open Set MeasureTheory Finset
open scoped Interval BigOperators

namespace Frankl

private theorem concave_intervalIntegrable {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 1) f) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hcont : ContinuousOn f (Set.Ioo 0 1) := by
    simpa using hf.continuousOn_interior
  let lo := min (f 0) (f 1)
  have lower (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : lo ≤ f x := by
    have H := hf.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hx.2) hx.1 (show 1-x+x=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at H
    apply le_trans _ H
    calc lo = (1-x)*lo + x*lo := by ring
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith [hx.2]))
           (mul_le_mul_of_nonneg_left (min_le_right ..) hx.1)
  apply IntegrableOn.of_bound (by simp) (hcont.aestronglyMeasurable measurableSet_Ioo)
    (|lo| + 2 * |f (1/2)|)
  rw [ae_restrict_iff' measurableSet_Ioo]
  apply Filter.Eventually.of_forall
  intro x hx
  have h₁ : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have h₂ : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have H := hf.2 h₁ h₂ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at H
  rw [show 1/2*x+1/2*(1-x)=1/2 by ring] at H
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [lower x h₁, neg_abs_le lo, abs_nonneg (f (1/2))]
  · linarith [lower _ h₂, neg_abs_le lo, le_abs_self (f (1/2))]

/-- Integrating the pair of values at points reflected about the midpoint gives
the trapezoidal and midpoint bounds on a concave function. -/
theorem concave_cell_bounds {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hi : IntervalIntegrable f volume a b) :
    (b-a) * ((f a + f b) / 2) ≤ ∫ x in a..b, f x ∧
    (∫ x in a..b, f x) ≤ (b-a) * f ((a+b)/2) := by
  have hr : IntervalIntegrable (fun x => f (a+b-x)) volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      (hi.comp_sub_left (a+b)).symm
  have he : (∫ x in a..b, f (a+b-x)) = ∫ x in a..b, f x := by
    simp only [intervalIntegral.integral_comp_sub_left, add_sub_cancel_left, add_sub_cancel_right]
  have hsum : (∫ x in a..b, (f x + f (a+b-x))) = 2 * ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_add hi hr, he, two_mul]
  have hmema : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hmemb : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  have chord (x : ℝ) (hx : x ∈ Icc a b) :
      (b-x)/(b-a)*f a + (x-a)/(b-a)*f b ≤ f x := by
    have hpos := sub_pos.mpr hab
    have h := hf.2 hmema hmemb (div_nonneg (sub_nonneg.mpr hx.2) hpos.le)
        (div_nonneg (sub_nonneg.mpr hx.1) hpos.le)
        (show (b-x)/(b-a) + (x-a)/(b-a) = 1 by field_simp; ring)
    simp only [smul_eq_mul] at h
    rwa [show (b-x)/(b-a)*a + (x-a)/(b-a)*b = x by field_simp; ring] at h
  constructor
  · have h := intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_const (c := f a + f b)) (hi.add hr) (fun x hx => by
      have h₁ := chord x hx
      have h₂ := chord (a+b-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      change f a + f b ≤ f x + f (a+b-x)
      convert add_le_add h₁ h₂ using 1
      field_simp
      ring)
    rw [intervalIntegral.integral_const, smul_eq_mul, hsum] at h
    linarith
  · have h := intervalIntegral.integral_mono_on hab.le (hi.add hr)
        (intervalIntegrable_const (c := 2 * f ((a+b)/2))) (fun x hx => by
      have H := hf.2 (show x ∈ Icc (0:ℝ) 1 from ⟨ha.trans hx.1, hx.2.trans hb⟩)
        (show a+b-x ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
      simp only [smul_eq_mul] at H
      rw [show 1/2*x+1/2*(a+b-x)=(a+b)/2 by ring] at H
      change f x + f (a+b-x) ≤ 2 * f ((a+b)/2)
      linarith)
    rw [hsum, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

private theorem grid_cell {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j < n) :
    0 ≤ (j:ℝ)/n ∧ (j:ℝ)/n < (↑(j+1):ℝ)/n ∧ (↑(j+1):ℝ)/n ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact ⟨by positivity, (div_lt_div_iff_of_pos_right hn').mpr (by norm_num),
    (div_le_one hn').mpr (by exact_mod_cast hj)⟩

private theorem grid_integrable {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume 0 1) (j : ℕ) (hj : j < n) :
    IntervalIntegrable f volume ((j:ℝ)/n) ((↑(j+1):ℝ)/n) := by
  obtain ⟨ha, hab, hb⟩ := grid_cell hn hj
  apply hi.mono_set
  rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

/-- Rank means at j/(n+1), j=1,…,n, dominate the uniform integral.
The rank point is a convex combination of its cell midpoint and 1/2. -/
theorem integral_le_rank_mean {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hi : IntervalIntegrable f volume 0 1) {n : ℕ} (hn : 0 < n) :
    (∫ x in (0:ℝ)..1, f x) ≤ (∑ j ∈ range n, f (((j:ℝ)+1)/(n+1))) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hden : (0:ℝ) < n+1 := by positivity
  let I := ∫ x in (0:ℝ)..1, f x
  let part := fun j : ℕ => ∫ x in (j:ℝ)/n..(↑(j+1):ℝ)/n, f x
  have hs : ∑ j ∈ range n, part j = I := by
    simpa [part, I, hn'.ne'] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j:ℝ)/n) (grid_integrable hn hi)
  have hcenter : I ≤ f (1/2) := by
    simpa [I] using (concave_cell_bounds hf (a := 0) (b := 1) (by norm_num)
      (by norm_num) (by norm_num) hi).2
  have H (j : ℕ) (hj : j ∈ range n) :
      ((n:ℝ)^2 * part j + I) / (n+1) ≤ f (((j:ℝ)+1)/(n+1)) := by
    have h := mem_range.mp hj
    obtain ⟨ha, hab, hb⟩ := grid_cell hn h
    let mid := ((j:ℝ)/n+(↑(j+1):ℝ)/n)/2
    have hc := (concave_cell_bounds hf ha hab hb (grid_integrable hn hi j h)).2
    change part j ≤ _ * f mid at hc
    rw [show (↑(j+1):ℝ)/n-(j:ℝ)/n = 1/n by push_cast; ring] at hc
    have hc' : (n:ℝ) * part j ≤ f mid := by
      simpa [hn'.ne', ← mul_assoc] using mul_le_mul_of_nonneg_left hc hn'.le
    have hm : mid ∈ Icc (0:ℝ) 1 := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have H' := hf.2 hm (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
      (div_nonneg hn'.le hden.le) (show 0 ≤ 1/((n:ℝ)+1) by positivity)
      (show (n:ℝ)/(n+1)+1/(n+1)=1 by field_simp)
    simp only [smul_eq_mul] at H'
    rw [show (n:ℝ)/(n+1)*mid + 1/(n+1)*(1/2) = ((j:ℝ)+1)/(n+1) by
      dsimp [mid]; push_cast; field_simp; ring] at H'
    apply le_trans _ H'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [mul_le_mul_of_nonneg_left hc' hn'.le]
  have h := sum_le_sum H
  simp only [← sum_div, sum_add_distrib, ← mul_sum, hs, sum_const, card_range, nsmul_eq_mul] at h
  apply (le_div_iff₀ hn').mpr
  change I * n ≤ _
  apply le_trans _ h
  apply (le_div_iff₀ hden).mpr
  exact le_of_eq (by ring)

/-- The trapezoidal sum of node lower bounds is a lower bound on the integral. -/
theorem trapezoid_le_integral {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hi : IntervalIntegrable f volume 0 1) {k : ℕ} (hk : 0 < k) (l : ℕ → ℝ)
    (hl : ∀ j ≤ k, l j ≤ f ((j:ℝ)/k)) :
    (∑ j ∈ range k, (l j + l (j+1))) / (2*k) ≤ ∫ x in (0:ℝ)..1, f x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have H (j : ℕ) (hj : j ∈ range k) :
      (l j + l (j+1))/(2*k) ≤ ∫ x in (j:ℝ)/k..(↑(j+1):ℝ)/k, f x := by
    have h := mem_range.mp hj
    obtain ⟨ha, hab, hb⟩ := grid_cell hk h
    have hc := (concave_cell_bounds hf ha hab hb (grid_integrable hk hi j h)).1
    rw [show (↑(j+1):ℝ)/k-(j:ℝ)/k = 1/k by push_cast; ring] at hc
    apply le_trans _ hc
    calc
      _ ≤ (f ((j:ℝ)/k) + f ((↑(j+1):ℝ)/k)) / (2*k) :=
        div_le_div_of_nonneg_right (add_le_add (hl j h.le) (hl _ h)) (by positivity)
      _ = _ := by ring
  have H' := sum_le_sum H
  rw [← sum_div, intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j:ℝ)/k) (grid_integrable hk hi)] at H'
  simpa [hk'.ne'] using H'

/-- Both estimates in the paper's rank-integration lemma, for all positive grid sizes. -/
theorem integrating_ranks {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 1) f)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (l : ℕ → ℝ)
    (hl : ∀ j ≤ k, l j ≤ f ((j:ℝ)/k)) :
    (∑ j ∈ range k, (l j + l (j+1))) / (2*k) ≤ (∫ x in (0:ℝ)..1, f x) ∧
    (∫ x in (0:ℝ)..1, f x) ≤ (∑ j ∈ range n, f (((j:ℝ)+1)/(n+1))) / n :=
  ⟨trapezoid_le_integral hf (concave_intervalIntegrable hf) hk l hl,
   integral_le_rank_mean hf (concave_intervalIntegrable hf) hn⟩

end Frankl
