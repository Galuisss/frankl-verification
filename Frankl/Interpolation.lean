import Frankl.Moments

namespace Frankl
open FiniteLaw
variable {α : Type*} [Fintype α]

/-- Admissible shared-sign responses. -/
def IsResponse (x a : ℝ) : Prop := 0 ≤ a ∧ a ≤ x ∧ a ≤ 1-x

theorem IsResponse.unit {x a : ℝ} (h : IsResponse x a) : x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.1.trans h.2.1, by linarith [h.1, h.2.2]⟩

theorem IsResponse.joint {x y a b : ℝ} (hx : IsResponse x a) (hy : IsResponse y b) :
    x*y + a*b ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg hx.unit.1 hy.unit.1) (mul_nonneg hx.1 hy.1)
  · have h := mul_le_mul hx.2.1 hy.2.2 hy.1 hx.unit.1
    nlinarith [hx.unit.2]

theorem response_mean (p : FiniteLaw α) {X f : α → ℝ} (h : ∀ i, IsResponse (X i) (f i)) :
    IsResponse (p.mean X) (p.mean f) := by
  refine ⟨p.mean_nonneg (fun i => (h i).1), p.mean_mono (fun i => (h i).2.1), ?_⟩
  simpa only [mean_sub, mean_const] using
    p.mean_mono (g := fun i => 1-X i) (fun i => (h i).2.2)

theorem mean_binEntropy_le (p : FiniteLaw α) (X : α → ℝ) (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) :
    p.mean (fun i => Real.binEntropy (X i)) ≤ Real.binEntropy (p.mean X) :=
  Real.strictConcave_binEntropy.concaveOn.le_map_sum (fun i _ => p.nonneg i) p.total (fun i _ => hx i)

/-- Independent barycentric rounding extends the finite node inequalities to
every convex combination of nodes, including piecewise linear interpolation. -/
theorem interpolate_response (p q : FiniteLaw α) (X f T : α → ℝ)
    (hr : ∀ i, IsResponse (X i) (f i))
    (h : ∀ i j, Real.log 2 * T i * T j ≤ Real.binEntropy (X i * X j + f i * f j)) :
    Real.log 2 * p.mean T * q.mean T ≤
      Real.binEntropy (p.mean X * q.mean X + p.mean f * q.mean f) := by
  have H (i) : Real.log 2 * T i * q.mean T ≤ Real.binEntropy (X i * q.mean X + f i * q.mean f) := by
    have h₁ := q.mean_mono (h i)
    have h₂ := mean_binEntropy_le q _ fun j => (hr i).joint (hr j)
    simpa only [mean_smul, mean_add] using h₁.trans h₂
  have h₁ := p.mean_mono H
  have h₂ := mean_binEntropy_le p _ fun i => (hr i).joint (response_mean q hr)
  have H' := h₁.trans h₂
  simp_rw [show ∀ i, Real.log 2 * T i * q.mean T = (Real.log 2 * q.mean T) * T i by intros; ring,
    mul_comm (X _) (q.mean X), mul_comm (f _) (q.mean f)] at H'
  simp only [mean_smul, mean_add] at H'
  simpa only [mul_assoc, mul_comm, mul_left_comm] using H'

noncomputable def blend (v a b : ℝ) := (1-v)*a+v*b

/-- Find a segment crossing a given height on a mesh. -/
theorem exists_bracketing_nodes (node : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (h₀ : node 0 ≤ x) (hnx : x ≤ node n) :
    ∃ j < n, node j ≤ x ∧ x ≤ node (j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : node n ≤ x
    · exact ⟨n, Nat.lt_succ_self _, h, hnx⟩
    · cases n with
      | zero => exact (h h₀).elim
      | succ m =>
        obtain ⟨j,hj,h₁,h₂⟩ := ih (by omega) (le_of_not_ge h)
        exact ⟨j, by omega, h₁, h₂⟩

theorem exists_blend_nodes (node : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (h₀ : node 0 ≤ x) (hnx : x ≤ node n) :
    ∃ j < n, ∃ v ∈ Set.Icc (0:ℝ) 1, x = blend v (node j) (node (j+1)) := by
  obtain ⟨j,hj,hl,hr⟩ := exists_bracketing_nodes node hn h₀ hnx
  rcases eq_or_lt_of_le (hl.trans hr) with he | he
  · exact ⟨j, hj, 0, ⟨le_rfl, zero_le_one⟩, by simp [blend, le_antisymm (hr.trans he.ge) hl]⟩
  · let v := (x-node j)/(node (j+1)-node j)
    have hd := sub_pos.mpr he
    refine ⟨j,hj,v, ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
      (div_le_one hd).mpr (by linarith)⟩, ?_⟩
    dsimp [blend,v]
    field_simp
    ring

noncomputable def twoNodeLaw {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) : FiniteLaw Bool where
  mass i := if i then v else 1-v
  nonneg i := by cases i <;> simp [hv.1, hv.2]
  total := by simp [Fintype.sum_bool]

theorem mean_twoNode {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (f : Bool → ℝ) :
    (twoNodeLaw hv).mean f = blend v (f false) (f true) := by
  simp [twoNodeLaw, mean, Fintype.sum_bool, blend, add_comm]

end Frankl
