import Frankl.TwoBitTrace

/-! The two-bit improvement in the fixed-trace proposition. -/

noncomputable section

namespace Frankl

variable {α : Type*} [DecidableEq α]

/-- Equation (twobits): the entropy correction available from two selected columns. -/
theorem fixed_two_bit_bound {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (hp : maxFrequency F ≤ 2/5) :
    2 * baselineMean * dOne (maxFrequency F) ≤ (maxFrequency F - cStar) * Real.log F.card := by
  obtain ⟨i, hi, j, hj, hij, t, δ, hpi, hpt, htc, htp, hδ, htable, hP⟩ := exists_twoBit_pair hu hn hp
  have hpc : cStar ≤ maxFrequency F := cStar_le_cUC.trans (cUC_le_maxFrequency hu hn)
  have hLaw : twoBitTrace F hn.nonempty i j =
      twoBitLaw (maxFrequency F) t δ (fun z => (hP z).le) := by
    ext z
    exact htable z
  have hf := twoBit_family_fixed_trace_bound hu hn i j hij
  dsimp only at hf
  rw [hLaw, ← twoBitGain_eq_traceGain] at hf
  have hEntropy := twoBit_trace_entropy_margin hP hpc hp
  exact twoBit_fixed_bound hpc hp htc htp hδ hP hEntropy.le hf

/-- The same inequality with the one-bit gain and baseline mean expanded. -/
theorem fixed_two_bit_bound_ratio {F : Family α} (hu : UnionClosed F) (hn : HasNonempty F)
    (hp : maxFrequency F ≤ 2/5) :
    2 * (1 - cStar) * (maxFrequency F * (1 - maxFrequency F) *
        Real.log ((1 - maxFrequency F) / maxFrequency F)) ≤
      (maxFrequency F - cStar) * Real.log F.card := by
  have hpc : cStar ≤ maxFrequency F := cStar_le_cUC.trans (cUC_le_maxFrequency hu hn)
  have hpos : 0 < maxFrequency F := by linarith [twoBit_constant_bounds.1]
  have hlt : maxFrequency F < 1 := hp.trans_lt (by norm_num : (2/5 : ℝ) < 1)
  have h := fixed_two_bit_bound hu hn hp
  rw [dOne_eq_ratio hpos hlt] at h
  exact h

end Frankl
