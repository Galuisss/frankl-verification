import Frankl.Ranks
import Frankl.CertificateArithmetic

open Finset
namespace Frankl

/-- Each rank may carry a different posterior law, hence a different affine
function of rank. The finite lower envelope is concave. -/
theorem rank_mean_of_node_bounds {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : ℕ → ℝ → ℝ) (l : ℕ → ℝ)
    (hf : ∀ i < n, ConcaveOn ℝ (Set.Icc 0 1) (f i))
    (hl : ∀ i < n, ∀ j ≤ k, l j ≤ f i ((j:ℝ)/k)) :
    (∑ j ∈ range k, (l j+l (j+1)))/(2*k) ≤
      (∑ i ∈ range n, f i (((i:ℝ)+1)/(n+1)))/n := by
  have Hn : (range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  let F := fun w => (range n).inf' Hn (fun i => f i w)
  have hF (i) (hi : i ∈ range n) (w) : F w ≤ f i w := Finset.inf'_le _ hi
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) F := by
    refine ⟨convex_Icc .., ?_⟩
    intro x hx y hy a b ha hb hab
    apply Finset.le_inf'
    intro i hi
    exact (add_le_add (mul_le_mul_of_nonneg_left (hF i hi x) ha)
        (mul_le_mul_of_nonneg_left (hF i hi y) hb)).trans
      ((hf i (Finset.mem_range.mp hi)).2 hx hy ha hb hab)
  have hnodes (j) (hj : j ≤ k) : l j ≤ F ((j:ℝ)/k) :=
    Finset.le_inf' _ _ fun i hi => hl i (mem_range.mp hi) j hj
  obtain ⟨hlo,hhi⟩ := integrating_ranks hconc hn hk l hnodes
  exact (hlo.trans hhi).trans (div_le_div_of_nonneg_right
    (sum_le_sum (fun i hi => hF i hi _)) (Nat.cast_nonneg n))

noncomputable def rankNode (j : ℕ) : ℝ := ((Certificate.rankEntries[j]?.getD 0 : ℤ) : ℝ) / 10^7

theorem rankNode_area :
    (∑ j ∈ range 24, (rankNode j + rankNode (j+1))) / (2*(24:ℝ)) = 41/80000000 := by
  norm_num [rankNode, Certificate.rankEntries, Finset.sum_range_succ]

/-- The printed table keeps a positive rank budget after allowing every
conditional absence mean to be up to 10⁻⁹ below the reference value. -/
theorem rank_positive_of_affine_bounds {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i < n, ConcaveOn ℝ (Set.Icc 0 1) (f i))
    (hl : ∀ i < n, ∀ j ≤ 24, rankNode j - 134/10^9 ≤ f i ((j:ℝ)/24)) :
    0 < ∑ i ∈ range n, f i (((i:ℝ)+1)/(n+1)) := by
  have H := rank_mean_of_node_bounds hn (k := 24) (by decide) f
    (fun j => rankNode j - 134/10^9) hf (by simpa using hl)
  norm_num at H
  have heq : (∑ j ∈ range 24, (rankNode j - 134/10^9 + (rankNode (j+1)-134/10^9))) =
      (∑ j ∈ range 24, (rankNode j + rankNode (j+1))) - 24*(268/10^9) := by
    simp_rw [show ∀ j, (rankNode j-134/10^9)+(rankNode (j+1)-134/10^9)
      = (rankNode j+rankNode (j+1))-268/10^9 by intros; ring]
    simp [sum_sub_distrib]
  have hArea := rankNode_area
  norm_num at hArea
  have hpos : 0 < (∑ i ∈ range n, f i (((i:ℝ)+1)/(n+1)))/n := by linarith
  exact (div_pos_iff_of_pos_right (by exact_mod_cast hn : (0:ℝ) < n)).mp hpos

end Frankl
