import Frankl.Contact
import Frankl.CertificateLog

namespace Frankl
open Real Certificate

/-- The contact needs a more accurate enclosure than the knot tests. -/
private theorem log_interval (x : ℚ) (hx : 0 < x) (n : ℕ) :
    let t := (x-1)/(x+1)
    |log (x:ℝ) - (oddLogSum t n : ℝ)| ≤
      (2*|t|^(2*n+1)/(1-t^2) : ℚ) := by
  intro t
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have ht : |(t : ℝ)| < 1 := by
    dsimp [t]; push_cast; rw [abs_lt]
    constructor
    · apply (lt_div_iff₀ (by linarith)).2
      linarith
    · apply (div_lt_iff₀ (by linarith)).2
      linarith
  have H := Real.sum_range_sub_log_div_le ht n
  have hr : (1+(t:ℝ))/(1-(t:ℝ)) = (x:ℝ) := by
    dsimp [t]; push_cast; field_simp; ring
  rw [hr] at H
  rw [oddLogSum_cast]
  push_cast
  calc
    _ = 2*|1/2*log (x:ℝ) - ∑ i ∈ Finset.range n, (t:ℝ)^(2*i+1)/(2*i+1)| := by
      exact (show ∀ u v : ℝ, |u-2*v| = 2*|1/2*u-v| from fun u v => by
        rw [show u-2*v = 2*(1/2*u-v) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]) _ _
    _ ≤ _ := by
      calc _ ≤ 2*(|(t:ℝ)|^(2*n+1)/(1-(t:ℝ)^2)) := mul_le_mul_of_nonneg_left H (by norm_num)
           _ = _ := by ring

def contactLo : ℚ := 69090773872540775 / 10^17
def contactHi : ℚ := 69090773872540776 / 10^17

def logCenter (x : ℚ) (n : ℕ) := oddLogSum ((x-1)/(x+1)) n
def logRadius (x : ℚ) (n : ℕ) := 2*|((x-1)/(x+1))|^(2*n+1)/(1-((x-1)/(x+1))^2)

theorem log_limits (x : ℚ) (hx : 0 < x) (n : ℕ) :
    ((logCenter x n - logRadius x n : ℚ):ℝ) ≤ log (x:ℝ) ∧
    log (x:ℝ) ≤ ((logCenter x n + logRadius x n : ℚ):ℝ) := by
  have H := abs_le.mp (log_interval x hx n)
  unfold logCenter logRadius
  push_cast at *
  constructor <;> linarith

private theorem equation_limits (x : ℚ) (hx : 0 < x) (hx' : x < 1) (n : ℕ) :
    let a := 1-x
    let b := 1+x
    ((a*(logCenter a n-logRadius a n)+x*(logCenter b n-logRadius b n):ℚ):ℝ) ≤ contactEquation x ∧
    contactEquation x ≤ ((a*(logCenter a n+logRadius a n)+x*(logCenter b n+logRadius b n):ℚ):ℝ) := by
  dsimp only
  have A := log_limits (1-x) (sub_pos.mpr hx') n
  have B := log_limits (1+x) (by linarith) n
  have hxR : (0:ℝ) < x := by exact_mod_cast hx
  have hxR' : (x:ℝ) < 1 := by exact_mod_cast hx'
  unfold contactEquation
  push_cast at *
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left A.1 (by linarith))
      (mul_le_mul_of_nonneg_left B.1 hxR.le)
  · exact add_le_add (mul_le_mul_of_nonneg_left A.2 (by linarith))
      (mul_le_mul_of_nonneg_left B.2 hxR.le)

set_option maxRecDepth 10000 in
theorem contact_lo_neg : contactEquation contactLo < 0 := by
  have H := (equation_limits contactLo (by norm_num [contactLo]) (by norm_num [contactLo]) 35).2
  apply lt_of_le_of_lt H
  exact_mod_cast (by decide +kernel : (1-contactLo)*(logCenter (1-contactLo) 35+logRadius (1-contactLo) 35)
    +contactLo*(logCenter (1+contactLo) 35+logRadius (1+contactLo) 35) < 0)

set_option maxRecDepth 10000 in
theorem contact_hi_pos : 0 < contactEquation contactHi := by
  have H := (equation_limits contactHi (by norm_num [contactHi]) (by norm_num [contactHi]) 35).1
  apply lt_of_lt_of_le _ H
  exact_mod_cast (by decide +kernel : 0 < (1-contactHi)*(logCenter (1-contactHi) 35-logRadius (1-contactHi) 35)
    +contactHi*(logCenter (1+contactHi) 35-logRadius (1+contactHi) 35))

theorem exists_contact : ∃ r ∈ Set.Ioo (contactLo:ℝ) (contactHi:ℝ), contactEquation r = 0 := by
  have h₁ : (0:ℝ) ≤ contactLo := by norm_num [contactLo]
  have h₂ : (contactHi:ℝ) ≤ 1 := by norm_num [contactHi]
  have h := intermediate_value_Icc
    (show (contactLo:ℝ) ≤ contactHi by norm_num [contactLo,contactHi])
    (contact_continuous.mono (Set.Icc_subset_Icc h₁ h₂))
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨contact_lo_neg.le,contact_hi_pos.le⟩)
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 (fun eq => ?_), lt_of_le_of_ne hr.2 (fun eq => ?_)⟩, he⟩
  · have := contact_lo_neg; rw [eq,he] at this; exact lt_irrefl _ this
  · have := contact_hi_pos; rw [← eq,he] at this; exact lt_irrefl _ this

noncomputable def contactRoot : ℝ := exists_contact.choose

theorem contactRoot_mem : contactRoot ∈ Set.Ioo (contactLo:ℝ) (contactHi:ℝ) :=
  exists_contact.choose_spec.1

theorem contactRoot_eq_zero : contactEquation contactRoot = 0 := exists_contact.choose_spec.2

noncomputable def cStar : ℝ :=
  1/2 - (1-contactRoot)*log (1+contactRoot)/(2*log 2)

end Frankl
