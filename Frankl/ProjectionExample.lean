import Frankl.OptionalProjection
import Frankl.FastLog

namespace Frankl
open Finset Real FiniteLaw Numerics
noncomputable section

private theorem projection_coefficient :
    0 < 1-8/15*log 2 ∧ log (3/2)/log 2 < 929/1000*(1-8/15*log 2) := by
  have l := mem_fastLog (q:=2) (by norm_num) 3
  have u := mem_fastLog (q:=3/2) (by norm_num) 3
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr
    (show (69314/10^5:ℚ) ≤ (fastLog 2).lo by decide +kernel)
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr
    (show (fastLog 2).hi ≤ (69315/10^5:ℚ) by decide +kernel)
  have h₃ := (Rat.cast_le (K:=ℝ)).mpr
    (show (fastLog (3/2)).hi ≤ (40547/10^5:ℚ) by decide +kernel)
  have L := h₁.trans l.1
  have U := l.2.trans h₂
  have T := u.2.trans h₃
  push_cast at L U T
  have hp : 0 < log (2:ℝ) := log_pos (by norm_num)
  refine ⟨by linarith, (div_lt_iff₀ hp).mpr ?_⟩
  have H := mul_le_mul (show (929/1000:ℝ)*(1-8/15*(69315/10^5)) ≤
      929/1000*(1-8/15*log 2) by linarith) L (by norm_num) (by linarith : 0 ≤ 929/1000*(1-8/15*log 2))
  linarith only [H,T]

/-- Entropy carried by any collection of the high-entropy, low-presence bits
from the paper's projection example, including a collection chosen in a fibre. -/
theorem rare_bits_entropy_fraction {n : ℕ} {F : Family (Fin n)} (hF : UnionClosed F)
    (hsize : 1<F.card) (p : FiniteLaw {A // A∈F}) (S : Finset (Fin n))
    (he : ∀ i ∈ S, 60/100 ≤ p.localEntropy (fun A => presenceBits A.1) i)
    (hf : ∀ i ∈ S, p.mean (fun A => if i∈A.1 then 1 else 0) ≤ 32/100) :
    (∑ i ∈ S, p.localEntropy (fun A => presenceBits A.1) i) < 929/1000*log F.card := by
  let e := fun i : Fin n => p.localEntropy (fun A => presenceBits A.1) i
  let f := fun i : Fin n => p.mean (fun A => if i∈A.1 then 1 else 0)
  let t : ℝ := 1-8/15*log 2
  have hp : 0<log (2:ℝ) := log_pos (by norm_num)
  have hsum : t*(∑ i ∈ S,e i) ≤ ∑ i, max (e i-log 2*f i) 0 := by
    rw [mul_sum]
    apply (sum_le_sum _).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => le_max_right _ _)
    intro i hi
    have h : f i ≤ 8/15*e i := by linarith only [hf i hi,he i hi]
    have H := mul_le_mul_of_nonneg_left h hp.le
    exact (show t*e i ≤ e i-log 2*f i by dsimp [t]; linarith only [H]).trans (le_max_left ..)
  have H := restricted_positive_part_budget hF (card_pos.mp (by omega)) p hp
  change (∑ i, max (e i-log 2*f i) 0) ≤ _ at H
  rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),show 1+(2:ℝ)⁻¹=3/2 by norm_num] at H
  have hn := log_pos (show (1:ℝ)<F.card by exact_mod_cast hsize)
  have hh := (hsum.trans H).trans_lt (mul_lt_mul_of_pos_right projection_coefficient.2 hn)
  apply (mul_lt_mul_iff_right₀ (a:=t) projection_coefficient.1).mp
  simpa only [mul_assoc,mul_left_comm,mul_comm,t] using hh

end
end Frankl
