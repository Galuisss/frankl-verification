import Frankl.ResidualCells.RAll
import Frankl.Tail

namespace Frankl
open Real Set Numerics
noncomputable section

private theorem center_minimum {x : ℝ} (hx : x ∈ Icc (0.68:ℝ) 0.70) : 0 ≤ residualNumerator x := by
  have hr := contactRoot_mem
  norm_num [contactLo,contactHi] at hr
  have hc : contactRoot ∈ Icc (0.68:ℝ) 0.70 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have inside {t : ℝ} (ht : t ∈ Icc (0.68:ℝ) 0.70) : t ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hD : MonotoneOn residualDerivative (Icc (0.68:ℝ) 0.70) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun t ht => (residualDerivative_hasDeriv (inside ht)).continuousAt.continuousWithinAt)
      (fun t ht => (residualDerivative_hasDeriv (inside (interior_subset ht))).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    exact CCover t (by change _ ∧ _; norm_num at ht' ⊢; exact ht')
  rcases le_total x contactRoot with hs|hs
  · obtain ⟨t,ht,he⟩ := centered_formula (Set.right_mem_Icc.mpr hs) (Set.left_mem_Icc.mpr hs)
      (fun v hv => residual_hasDeriv (inside ⟨hx.1.trans hv.1,hv.2.trans hc.2⟩))
    have ht' := hD ⟨hx.1.trans ht.1,ht.2.trans hc.2⟩ hc ht.2
    rw [residual_at_contact.2] at ht'
    rw [he,residual_at_contact.1,zero_add]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) ht'
  · obtain ⟨t,ht,he⟩ := centered_formula (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
      (fun v hv => residual_hasDeriv (inside ⟨hc.1.trans hv.1,hv.2.trans hx.2⟩))
    have ht' := hD hc ⟨hc.1.trans ht.1,ht.2.trans hx.2⟩ ht.1
    rw [residual_at_contact.2] at ht'
    rw [he,residual_at_contact.1,zero_add]
    exact mul_nonneg (sub_nonneg.mpr hs) ht'

theorem residualNumerator_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ residualNumerator x := by
  by_cases hL : x ≤ 1/65536
  · exact residual_nonneg_end hx (.inl hL)
  by_cases hR : 1-1/65536 ≤ x
  · exact residual_nonneg_end hx (.inr hR)
  by_cases h : x ≤ 0.68
  · apply LCover x; change _ ∧ _; norm_num at * <;> constructor <;> linarith
  by_cases h' : 0.70 ≤ x
  · apply RCover x; change _ ∧ _; norm_num at * <;> constructor <;> linarith
  · exact center_minimum ⟨by linarith,by linarith⟩

/-- Diagonal comparison and the clipped normalized residual of the local proposition. -/
theorem baseline_diagonal {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    deficit x x ≤ gainWeight * binEntropy (diagonalInput x) :=
  sub_nonneg.mp (residualNumerator_nonneg hx)

theorem phi_sq_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (phi x)^2 * log 2 = binEntropy (diagonalInput x) := by
  apply (eq_div_iff (log_pos (by norm_num : (1:ℝ)<2)).ne').mp
  exact sq_sqrt (div_nonneg (binEntropy_nonneg (diagonalInput_unit hx).1 (diagonalInput_unit hx).2)
    (log_pos (by norm_num : (1:ℝ)<2)).le)

theorem residualFeature_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ residualFeature x ∧ residualFeature x ≤ baselineQ*phi x := by
  have hd := baseline_diagonal hx
  rw [←phi_sq_eq hx] at hd
  have hφ := (phi_unit hx).1
  have hQ : baselineQ = gainWeight*log 2 := rfl
  have hn := deficit_diag_nonneg hx
  unfold residualFeature
  refine ⟨?_,sub_le_self _ (div_nonneg hn hφ)⟩
  rcases hφ.eq_or_lt with hz|hp
  · simp [←hz]
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    nlinarith only [hQ,hd,congrArg (fun k : ℝ => k*(phi x)^2) hQ]

end
end Frankl
