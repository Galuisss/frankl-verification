import Frankl.CertificateLog

/-! Sound enclosure rules for the continuous certificate features. -/

namespace Frankl.Certificate

/-- A rational closed interval enclosing a real quantity. -/
def Encloses (lo hi : ℚ) (x : ℝ) : Prop := (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)

theorem encloses_sqrt {lo hi : ℚ} {x : ℝ} (hlo : 0 ≤ lo)
    (hhi : 0 ≤ hi) (hl : (lo : ℝ)^2 ≤ x) (hu : x ≤ (hi : ℝ)^2) :
    Encloses lo hi (Real.sqrt x) := by
  have hl0 : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hu0 : (0 : ℝ) ≤ hi := by exact_mod_cast hhi
  constructor
  · exact (Real.le_sqrt hl0 (by nlinarith [sq_nonneg (lo : ℝ)])).2 hl
  · exact (Real.sqrt_le_left hu0).2 hu

/-- Monotonicity extends rational endpoint log certificates across an interval. -/
theorem encloses_log {a b lo hi : ℚ} {x : ℝ} (ha : 0 < a)
    (hx : Encloses a b x)
    (hl : (lo : ℝ) ≤ Real.log (a : ℝ))
    (hu : Real.log (b : ℝ) ≤ (hi : ℝ)) : Encloses lo hi (Real.log x) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact ⟨hl.trans (Real.log_le_log ha' hx.1),
    (Real.log_le_log (ha'.trans_le hx.1) hx.2).trans hu⟩

/-- Concavity supplies the lower endpoint hull for binary entropy. -/
theorem entropy_lower_hull {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : a ≤ x ∧ x ≤ b) :
    min (Real.binEntropy a) (Real.binEntropy b) ≤ Real.binEntropy x := by
  have hab : a ≤ b := hx.1.trans hx.2
  apply Real.strictConcave_binEntropy.concaveOn.ge_on_segment
    ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  rw [segment_eq_Icc hab]
  exact hx

/-- The endpoint hull, with the possible maximum at `1/2`, encloses binary entropy. -/
theorem encloses_entropy {a b la ua lb ub u2 : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : Encloses a b x)
    (hA : Encloses la ua (Real.binEntropy (a : ℝ)))
    (hB : Encloses lb ub (Real.binEntropy (b : ℝ)))
    (h2 : Real.log 2 ≤ (u2 : ℝ)) :
    Encloses (min la lb) (if b < 1/2 then ub else if 1/2 < a then ua else u2)
      (Real.binEntropy x) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  constructor
  · have hh := entropy_lower_hull ha' hb' hx
    have hmin : ((min la lb : ℚ) : ℝ) ≤
        min (Real.binEntropy (a : ℝ)) (Real.binEntropy (b : ℝ)) := by
      rw [Rat.cast_min]
      exact min_le_min hA.1 hB.1
    exact hmin.trans hh
  · split_ifs with hright hleft
    · have hright' : (b : ℝ) < 2⁻¹ := by
        have hh := (Rat.cast_lt (K := ℝ)).mpr hright
        push_cast at hh
        simpa [one_div] using hh
      exact (Real.binEntropy_strictMonoOn.monotoneOn
        ⟨ha'.trans hx.1, hx.2.trans hright'.le⟩
        ⟨ha'.trans (hx.1.trans hx.2), hright'.le⟩ hx.2).trans hB.2
    · have hleft' : (2 : ℝ)⁻¹ < a := by
        have hh := (Rat.cast_lt (K := ℝ)).mpr hleft
        push_cast at hh
        simpa [one_div] using hh
      exact (Real.binEntropy_strictAntiOn.antitoneOn
        ⟨hleft'.le, (hx.1.trans hx.2).trans hb'⟩
        ⟨hleft'.le.trans hx.1, hx.2.trans hb'⟩ hx.1).trans hA.2
    · exact Real.binEntropy_le_log_two.trans h2

end Frankl.Certificate
