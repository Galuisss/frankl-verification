import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open scoped BigOperators

/-! Rational arithmetic in the manuscript's certificate. -/

namespace Frankl.Certificate

/-- The 25 integer rank bounds, in units of `10⁻⁷`. -/
def rankEntries : List ℤ :=
  [-110632, -94918, -80241, -66486, -53706, -41842, -30748, -20430,
    -11014, -2357, 5559, 12583, 18890, 24433, 29285, 33470, 36730,
    39256, 41003, 41846, 41832, 41017, 38999, 35930, 32696]

/-- Twice the trapezoidal sum, prior to the denominator `48 · 10⁷`. -/
theorem rank_numerator :
    2 * rankEntries.sum - (-110632) - 32696 = (246 : ℤ) := by
  norm_num [rankEntries]

/-- The exact trapezoidal mean of the printed rank bounds. -/
theorem rank_trapezoid :
    ((2 * rankEntries.sum - (-110632) - 32696 : ℤ) : ℚ) / (48 * 10^7) =
      41 / 80000000 := by
  rw [rank_numerator]
  norm_num

theorem rank_trapezoid_gt : (41 / 80000000 : ℚ) > 4 / 10^7 := by norm_num

/-- The tail contribution has the printed slack as soon as `m` has this lower bound. -/
theorem tail_margin {m : ℝ} (hm : 61711474 / 10^8 ≤ m) :
    63556 / 10^8 <
      (273024 / 10^5) * (2 * (m - 1636 / 10^6) - 1) - m -
      2 * (3917801 / 10^6) * (1636 / 10^6) := by
  linarith

/-- Coordinatewise rounding of coefficients down remains sound on nonnegative features. -/
theorem rounded_dot_le {n : ℕ} (coeff z : Fin n → ℝ) (rounded : Fin n → ℤ)
    (hcoeff : ∀ i, (rounded i : ℝ) / 10^8 ≤ coeff i)
    (hz : ∀ i, 0 ≤ z i) :
    ∑ i, (rounded i : ℝ) / 10^8 * z i ≤ ∑ i, coeff i * z i := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoeff i) (hz i)

/-- An integer box enclosure gives a lower bound for a signed coefficient. -/
theorem corner_le {c lo hi : ℤ} {z : ℝ}
    (hlo : (lo : ℝ) / 10^7 ≤ z) (hhi : z ≤ (hi : ℝ) / 10^7) :
    ((if 0 ≤ c then c * lo else c * hi : ℤ) : ℝ) / 10^15 ≤
      (c : ℝ) / 10^8 * z := by
  split_ifs with hc
  · have h := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ c by exact_mod_cast hc)
    push_cast
    nlinarith
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
    have h := mul_le_mul_of_nonpos_left hhi hc'
    push_cast
    nlinarith

/-- The manuscript's integer acceptance test, interpreted over the real numbers. -/
theorem integer_box_sound {n : ℕ} (coeff z : Fin n → ℝ)
    (rounded lower upper : Fin n → ℤ) (bound : ℤ)
    (hcoeff : ∀ i, (rounded i : ℝ) / 10^8 ≤ coeff i)
    (hz : ∀ i, 0 ≤ z i)
    (hlo : ∀ i, (lower i : ℝ) / 10^7 ≤ z i)
    (hhi : ∀ i, z i ≤ (upper i : ℝ) / 10^7)
    (hcheck : bound ≤ ∑ i, if 0 ≤ rounded i then rounded i * lower i
                         else rounded i * upper i) :
    (bound : ℝ) / 10^15 ≤ ∑ i, coeff i * z i := by
  have hcast : (bound : ℝ) ≤
      ∑ i, ((if 0 ≤ rounded i then rounded i * lower i
             else rounded i * upper i : ℤ) : ℝ) := by exact_mod_cast hcheck
  calc
    (bound : ℝ) / 10^15 ≤
        (∑ i, ((if 0 ≤ rounded i then rounded i * lower i
                 else rounded i * upper i : ℤ) : ℝ)) / 10^15 := by gcongr
    _ = ∑ i, ((if 0 ≤ rounded i then rounded i * lower i
               else rounded i * upper i : ℤ) : ℝ) / 10^15 := by rw [Finset.sum_div]
    _ ≤ ∑ i, (rounded i : ℝ) / 10^8 * z i :=
      Finset.sum_le_sum fun i _ => corner_le (hlo i) (hhi i)
    _ ≤ ∑ i, coeff i * z i := rounded_dot_le coeff z rounded hcoeff hz

end Frankl.Certificate
