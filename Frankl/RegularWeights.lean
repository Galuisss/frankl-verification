import Frankl.Family

/-! Greedy approximation by successively smaller rare-marker log weights. -/

noncomputable section

namespace Frankl

/-- Remainder after repeatedly taking the largest permitted multiple of a weight. -/
def weightResidual (w : ℕ → ℝ) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | k + 1 => weightResidual w L k -
      (⌊weightResidual w L k / w k⌋₊ : ℝ) * w k

/-- Number of markers used at one scale. -/
def weightDigit (w : ℕ → ℝ) (L : ℝ) (k : ℕ) : ℕ :=
  ⌊weightResidual w L k / w k⌋₊

private theorem floor_multiple_bounds {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) :
    0 ≤ L - (⌊L / w⌋₊ : ℝ) * w ∧ L - (⌊L / w⌋₊ : ℝ) * w < w := by
  have hle := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hL hw.le))
  have hlt := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (L / w))
  constructor <;> nlinarith

theorem weightResidual_nonneg {w : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ k, 0 < w k) (k : ℕ) : 0 ≤ weightResidual w L k := by
  induction k with
  | zero => exact hL
  | succ k ih => exact (floor_multiple_bounds ih (hw k)).1

theorem weightResidual_lt {w : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ k, 0 < w k) (k : ℕ) : weightResidual w L (k + 1) < w k :=
  (floor_multiple_bounds (weightResidual_nonneg hL hw k) (hw k)).2

/-- The selected marker weights sum to the original target minus the current remainder. -/
theorem weightResidual_eq_sub_sum (w : ℕ → ℝ) (L : ℝ) (k : ℕ) :
    weightResidual w L k = L - ∑ j ∈ Finset.range k, (weightDigit w L j : ℝ) * w j := by
  induction k with
  | zero => simp [weightResidual]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change weightResidual w L k - (weightDigit w L k : ℝ) * w k = _
    rw [ih]
    ring

/-- Every scale after the first uses fewer markers than the upper bound on the
    ratio of two successive weights. -/
theorem weightDigit_lt {w : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ k, 0 < w k) (N : ℕ) (hratio : ∀ k, w k ≤ N * w (k + 1)) (k : ℕ) :
    weightDigit w L (k + 1) < N := by
  unfold weightDigit
  apply (Nat.floor_lt (div_nonneg (weightResidual_nonneg hL hw _) (hw _).le)).2
  apply (div_lt_iff₀ (hw _)).2
  exact (weightResidual_lt hL hw k).trans_le (hratio k)

/-- The first scale costs at most L/w₀, and every later scale costs at most N. -/
theorem weightDigit_sum_le {w : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ k, 0 < w k) (N : ℕ) (hratio : ∀ k, w k ≤ N * w (k + 1)) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (weightDigit w L j : ℝ)) ≤ L / w 0 + N * k := by
  induction k with
  | zero =>
    simpa [weightDigit, weightResidual] using Nat.floor_le (div_nonneg hL (hw 0).le)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hd : (weightDigit w L (k + 1) : ℝ) ≤ N := by
      exact_mod_cast (weightDigit_lt hL hw N hratio k).le
    push_cast
    nlinarith

/-- Finite-scale form of the manuscript's marker-weight approximation. -/
theorem exists_marker_weight_approximation {w : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ k, 0 < w k) (N : ℕ) (hratio : ∀ k, w k ≤ N * w (k + 1)) (k : ℕ) :
    ∃ a : ℕ → ℕ,
      0 ≤ L - ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * w j ∧
      L - ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * w j < w k ∧
      (∑ j ∈ Finset.range (k + 1), (a j : ℝ)) ≤ L / w 0 + N * k := by
  refine ⟨weightDigit w L, ?_, ?_, weightDigit_sum_le hL hw N hratio k⟩
  · rw [← weightResidual_eq_sub_sum]
    exact weightResidual_nonneg hL hw _
  · rw [← weightResidual_eq_sub_sum]
    exact weightResidual_lt hL hw k

/-- The log-absence weight of the marker attached to a product with N^j rows. -/
def markerWeight (N j : ℕ) : ℝ := Real.log (1 + (N : ℝ)⁻¹ ^ j)

theorem markerWeight_pos {N : ℕ} (hN : 0 < N) (j : ℕ) : 0 < markerWeight N j := by
  apply Real.log_pos
  have hp : 0 < (N : ℝ)⁻¹ ^ j := by positivity
  linarith

/-- Bernoulli's inequality gives a uniform bound on successive marker-weight ratios. -/
theorem markerWeight_ratio {N : ℕ} (hN : 0 < N) (j : ℕ) :
    markerWeight N j ≤ N * markerWeight N (j + 1) := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let t : ℝ := (N : ℝ)⁻¹ ^ (j + 1)
  have ht : 0 ≤ t := by positivity
  have hBern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) N
  have hNt : (N : ℝ) * t = (N : ℝ)⁻¹ ^ j := by
    dsimp [t]
    rw [pow_succ]
    field_simp
  have hlog := Real.log_le_log (by positivity : 0 < 1 + (N : ℝ) * t) hBern
  rw [Real.log_pow, hNt] at hlog
  exact hlog

/-- The greedy marker schedule has exponentially fine final precision and a linear
    bound in the number of available scales. -/
theorem exists_marker_log_approximation {N : ℕ} (hN : 0 < N) (j₀ k : ℕ)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ a : ℕ → ℕ,
      0 ≤ L - ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * markerWeight N (j₀ + j) ∧
      L - ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * markerWeight N (j₀ + j) <
        markerWeight N (j₀ + k) ∧
      (∑ j ∈ Finset.range (k + 1), (a j : ℝ)) ≤ L / markerWeight N j₀ + N * k := by
  apply exists_marker_weight_approximation hL (fun j => markerWeight_pos hN _) N
  intro j
  simpa only [Nat.add_assoc] using markerWeight_ratio hN (j₀ + j)

/-- A scale with N^j≤k has weight at least 1/(2k). -/
theorem markerWeight_lower {N k j : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hp : N ^ j ≤ k) :
    1 / (2 * (k : ℝ)) ≤ markerWeight N j := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hNr
  let x : ℝ := (N : ℝ)⁻¹ ^ j
  have hx : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by positivity) ((inv_le_one₀ hNpos).mpr hNr)
  have hpowpos : 0 < (N : ℝ) ^ j := by positivity
  have hpowle : (N : ℝ) ^ j ≤ k := by exact_mod_cast hp
  have hxl : 1 / (k : ℝ) ≤ x := by
    simpa only [x, one_div, inv_pow] using one_div_le_one_div_of_le hpowpos hpowle
  have hlog : x / 2 ≤ Real.log (1 + x) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hx)
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < x + 2)).2
    nlinarith
  have heq : 1 / (2 * (k : ℝ)) = (1 / (k : ℝ)) / 2 := by ring
  rw [heq]
  exact (div_le_div_of_nonneg_right hxl (by norm_num)).trans hlog

/-- Starting at the logarithmic scale keeps the whole marker list linear in k. -/
theorem exists_linear_marker_schedule {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ a : ℕ → ℕ,
      0 ≤ L - ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * markerWeight N (Nat.log N k + j) ∧
      L - ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * markerWeight N (Nat.log N k + j) <
        markerWeight N (Nat.log N k + k) ∧
      (∑ j ∈ Finset.range (k + 1), (a j : ℝ)) ≤ (2 * L + N) * k := by
  have hNpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 1) hN
  obtain ⟨a, hlow, hhigh, hcount⟩ := exists_marker_log_approximation hNpos (Nat.log N k) k hL
  refine ⟨a, hlow, hhigh, hcount.trans ?_⟩
  have hlower := markerWeight_lower hN hk (Nat.pow_log_le_self N (by omega : k ≠ 0))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hwpos := markerWeight_pos hNpos (Nat.log N k)
  have hproduct : 1 ≤ (2 * (k : ℝ)) * markerWeight N (Nat.log N k) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * k)).mp hlower
  have hcost : L / markerWeight N (Nat.log N k) ≤ (2 * (k : ℝ)) * L := by
    apply (div_le_iff₀ hwpos).2
    have hmul := mul_le_mul_of_nonneg_left hproduct hL
    nlinarith
  nlinarith

/-- Converting a shortfall in log-absence weight into a frequency error. -/
theorem or_frequency_error {v b L t w : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hrelation : (1 - v) * Real.exp (-L) = 1 - b)
    (hrem0 : 0 ≤ L - t) (hremw : L - t ≤ w) :
    0 ≤ b - (1 - (1 - v) * Real.exp (-t)) ∧
      b - (1 - (1 - v) * Real.exp (-t)) ≤ Real.exp w - 1 := by
  have hexp : Real.exp (-t) = Real.exp (-L) * Real.exp (L - t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heq : b - (1 - (1 - v) * Real.exp (-t)) =
      (1 - b) * (Real.exp (L - t) - 1) := by
    rw [hexp]
    calc
      _ = b - 1 + ((1 - v) * Real.exp (-L)) * Real.exp (L - t) := by ring
      _ = _ := by rw [hrelation]; ring
  rw [heq]
  have hexp0 : 0 ≤ Real.exp (L - t) - 1 := by
    have h := Real.exp_le_exp.mpr hrem0
    simpa using h
  have hexpw : Real.exp (L - t) - 1 ≤ Real.exp w - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hremw) _
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hb1) hexp0
  · have h := mul_le_mul_of_nonneg_right (by linarith : 1 - b ≤ 1) hexp0
    have hle : (1 - b) * (Real.exp (L - t) - 1) ≤ Real.exp (L - t) - 1 := by simpa using h
    exact hle.trans hexpw

@[simp] theorem exp_markerWeight_sub_one {N : ℕ} (hN : 0 < N) (j : ℕ) :
    Real.exp (markerWeight N j) - 1 = (N : ℝ)⁻¹ ^ j := by
  rw [markerWeight, Real.exp_log (by positivity)]
  ring

end Frankl
