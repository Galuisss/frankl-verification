import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Frankl.Certificate

/-- Twice the odd Taylor sum of `atanh`. -/
def oddLogSum (t : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range n, t ^ (2*i+1) / (2*i+1)

/-- Logarithm approximation after multiplication by a power of two. -/
def logApprox (x : ℚ) (e : ℕ) : ℚ :=
  oddLogSum ((x*2^e-1)/(x*2^e+1)) 15 - e * oddLogSum (1/3) 15

lemma oddLogSum_cast (t : ℚ) (n : ℕ) :
    (oddLogSum t n : ℝ) =
      2 * ∑ i ∈ Finset.range n, (t : ℝ) ^ (2*i+1) / (2*i+1) := by
  simp only [oddLogSum]
  push_cast
  rfl

/-- Uniform error of the rational odd series on `[-1/3,1/3]`. -/
theorem oddLogSum_error {t : ℚ} (ht : |(t : ℝ)| ≤ 1/3) :
    |Real.log ((1+(t : ℝ))/(1-(t : ℝ))) - (oddLogSum t 15 : ℝ)| ≤ 1/10^13 := by
  have ht1 : |(t : ℝ)| < 1 := lt_of_le_of_lt ht (by norm_num)
  have h := Real.sum_range_sub_log_div_le ht1 15
  have hsq : (t : ℝ)^2 ≤ (1/3 : ℝ)^2 := by nlinarith [abs_le.mp ht]
  have he : |(t : ℝ)| ^ (2*15+1) / (1-(t : ℝ)^2) ≤
      (1/3 : ℝ) ^ (2*15+1) / (1-(1/3 : ℝ)^2) := by
    gcongr
  rw [oddLogSum_cast]
  have ha := (abs_le.mp h)
  have hb : (1/3 : ℝ) ^ (2*15+1) / (1-(1/3 : ℝ)^2) ≤ 1/(2*10^13) := by norm_num
  have hc : |Real.log ((1+(t : ℝ))/(1-(t : ℝ))) -
      2 * ∑ i ∈ Finset.range 15, (t : ℝ) ^ (2*i+1)/(2*i+1)| ≤
        2 * (|(t : ℝ)| ^ (2*15+1)/(1-(t : ℝ)^2)) := by
    rw [abs_le]
    constructor <;> linarith
  exact hc.trans (by linarith)

/-- A rational logarithm certificate, including range reduction. -/
theorem logApprox_error {x : ℚ} {e : ℕ} (hx : 0 < x)
    (hm : (1 : ℚ) ≤ x*2^e ∧ x*2^e ≤ 2) (he : e ≤ 10) :
    |Real.log (x : ℝ) - (logApprox x e : ℝ)| ≤ 2/10^12 := by
  let t : ℚ := (x*2^e-1)/(x*2^e+1)
  have hm' : (1 : ℝ) ≤ (x : ℝ)*2^e ∧ (x : ℝ)*2^e ≤ 2 := by exact_mod_cast hm
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have ht : |(t : ℝ)| ≤ 1/3 := by
    dsimp [t]
    push_cast
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ (by linarith : (0 : ℝ) < (x : ℝ)*2^e+1)).2
      nlinarith
    · apply (div_le_iff₀ (by linarith : (0 : ℝ) < (x : ℝ)*2^e+1)).2
      nlinarith
  have h := oddLogSum_error ht
  have h2 := oddLogSum_error (t := 1/3) (by norm_num)
  have hid : ((1+(t : ℝ))/(1-(t : ℝ))) = (x : ℝ)*2^e := by
    dsimp [t]
    push_cast
    field_simp
    ring
  rw [hid, Real.log_mul hx'.ne' (by positivity), Real.log_pow] at h
  norm_num at h2
  change |Real.log (x : ℝ) - ((oddLogSum t 15 : ℚ) - e*oddLogSum (1/3) 15 : ℚ)| ≤ _
  push_cast
  have hn : (e : ℝ) ≤ 10 := by exact_mod_cast he
  have hn0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hh := abs_le.mp h
  have hh2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> nlinarith

end Frankl.Certificate

namespace Frankl.Certificate

/-- An upper rational enclosure derived from the exact Taylor calculation. -/
theorem log_le_of_approx {x u : ℚ} {e : ℕ} (hx : 0 < x)
    (hm : (1 : ℚ) ≤ x*2^e ∧ x*2^e ≤ 2) (he : e ≤ 10)
    (hcheck : logApprox x e + 2/10^12 ≤ u) : Real.log (x : ℝ) ≤ u := by
  have h := (abs_le.mp (logApprox_error hx hm he)).2
  have hc := (Rat.cast_le (K := ℝ)).mpr hcheck
  push_cast at hc
  linarith

theorem log_two_upper : Real.log 2 ≤ (693147180561 / 10^12 : ℚ) := by
  have h := oddLogSum_error (t := 1/3) (by norm_num)
  have hs : (oddLogSum (1/3) 15 : ℝ) + 1/10^13 ≤ 693147180561/10^12 := by
    norm_num [oddLogSum, Finset.sum_range_succ]
  norm_num at h
  linarith [(abs_le.mp h).2]

/-- Rational log upper bounds certify a binary entropy minorant. -/
theorem entropy_minorant {p a b t : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t)
    (ha : Real.log (p : ℝ) ≤ a) (hb : Real.log (1-(p : ℝ)) ≤ b)
    (hcheck : (693147180561 / 10^12) * t ≤ -p*a-(1-p)*b) :
    Real.log 2 * (t : ℝ) ≤ Real.binEntropy (p : ℝ) := by
  have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1' : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hcheck' := (Rat.cast_le (K := ℝ)).mpr hcheck
  push_cast at hcheck'
  have h1 := mul_le_mul_of_nonneg_left ha hp'
  have h2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp1')
  have h3 := mul_le_mul_of_nonneg_right log_two_upper ht'
  simp only [Real.binEntropy, Real.log_inv]
  push_cast at h3
  nlinarith

end Frankl.Certificate

namespace Frankl.Certificate

/-- A lower rational enclosure derived from the exact Taylor calculation. -/
theorem le_log_of_approx {x l : ℚ} {e : ℕ} (hx : 0 < x)
    (hm : (1 : ℚ) ≤ x*2^e ∧ x*2^e ≤ 2) (he : e ≤ 10)
    (hcheck : l ≤ logApprox x e - 2/10^12) : (l : ℝ) ≤ Real.log (x : ℝ) := by
  have h := (abs_le.mp (logApprox_error hx hm he)).1
  have hc := (Rat.cast_le (K := ℝ)).mpr hcheck
  push_cast at hc
  linarith

/-- The precision required for the tail slack follows from the paper's root interval. -/
theorem m_lower_of_root_interval {r : ℝ}
    (hrl : 69090773872540775 / 10^17 ≤ r)
    (hru : r ≤ 69090773872540776 / 10^17) :
    61711474 / 10^8 ≤ 1/2+(1-r)*Real.log (1+r)/(2*Real.log 2) := by
  have hl : ((525265508239 / 10^12 : ℚ) : ℝ) ≤
      Real.log ((169090773872540775 / 10^17 : ℚ) : ℝ) := by
    apply le_log_of_approx (e := 0)
    · norm_num
    · norm_num
    · norm_num
    · norm_num [logApprox, oddLogSum, Finset.sum_range_succ]
  norm_num at hl
  have hp : (0 : ℝ) < 1+r := by linarith
  have hlog : (525265508239 / 10^12 : ℝ) ≤ Real.log (1+r) := by
    norm_num
    apply hl.trans (Real.log_le_log (by norm_num) ?_)
    norm_num
    linarith
  have hprod : ((1-69090773872540776/10^17) * (525265508239/10^12) : ℝ) ≤
      (1-r)*Real.log (1+r) := by
    apply mul_le_mul (by linarith) hlog (by norm_num) (by linarith)
  have htwo : (0 : ℝ) < 2*Real.log 2 := by positivity
  have hupper : Real.log 2 ≤ (693147180561/10^12 : ℝ) := by
    simpa using log_two_upper
  have hgoal : (61711474/10^8-1/2 : ℝ) * (2*Real.log 2) ≤
      (1-r)*Real.log (1+r) := by
    nlinarith
  have hdiv := (le_div_iff₀ htwo).2 hgoal
  linarith

end Frankl.Certificate
