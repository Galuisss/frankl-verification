import Frankl.ContactBounds
import Frankl.CertificateArithmetic

namespace Frankl
open Real

noncomputable def baselineMean := 1-cStar
noncomputable def baselineQ := (2*baselineMean-1)*log 2

theorem baselineQ_eq : baselineQ = (1-contactRoot)*log (1+contactRoot) := by
  unfold baselineQ baselineMean cStar
  have H : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

private theorem log_from_certificate (x l u : ℚ) (hx : 0<x)
    (hl : l ≤ logCenter x 24 - logRadius x 24)
    (hu : logCenter x 24 + logRadius x 24 ≤ u) :
    (l:ℝ) ≤ log (x:ℝ) ∧ log (x:ℝ) ≤ (u:ℝ) := by
  obtain ⟨hl', hu'⟩ := log_limits x hx 24
  exact ⟨(Rat.cast_le.mpr hl).trans hl',hu'.trans (Rat.cast_le.mpr hu)⟩

private theorem log_enclosure_0 :
    (525265508241942977234/10^21:ℝ) ≤ log (1.69090773872540775:ℝ) ∧ log (1.69090773872540775:ℝ) ≤ 525265508241942977235/10^21 := by
  have H := log_from_certificate (1.69090773872540775:ℚ) (525265508241942977234/10^21) (525265508241942977235/10^21) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  norm_num at H ⊢
  exact H

private theorem log_enclosure_1 :
    (525265508241942983148/10^21:ℝ) ≤ log (1.69090773872540776:ℝ) ∧ log (1.69090773872540776:ℝ) ≤ 525265508241942983149/10^21 := by
  have H := log_from_certificate (1.69090773872540776:ℚ) (525265508241942983148/10^21) (525265508241942983149/10^21) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  norm_num at H ⊢
  exact H

private theorem log_enclosure_2 :
    (693147180559945309417/10^21:ℝ) ≤ log (2:ℝ) ∧ log (2:ℝ) ≤ 693147180559945309418/10^21 := by
  have H := log_from_certificate (2:ℚ) (693147180559945309417/10^21) (693147180559945309418/10^21) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  norm_num at H ⊢
  exact H

theorem baseline_constant_bounds :
    61711474003320219/(10^17:ℝ) ≤ baselineMean ∧ baselineMean ≤ 61711474003320222/10^17 ∧
    16235550371205011/(10^17:ℝ) ≤ baselineQ ∧ baselineQ ≤ 16235550371205014/10^17 := by
  have hr := contactRoot_mem
  norm_num [contactLo, contactHi] at hr
  have hl := log_enclosure_0.1.trans (log_le_log (by norm_num)
    (show 1.69090773872540775 ≤ 1+contactRoot by linarith [hr.1]))
  have hu := (log_le_log (show 0 < 1+contactRoot by linarith [hr.1])
    (show 1+contactRoot ≤ 1.69090773872540776 by linarith [hr.2])).trans log_enclosure_1.2
  have hlow := mul_le_mul (show 1-0.69090773872540776 ≤ 1-contactRoot by linarith [hr.2])
    hl (by norm_num) (by linarith [hr.2])
  have hhigh := mul_le_mul (show 1-contactRoot ≤ 1-0.69090773872540775 by linarith [hr.1])
    hu (by linarith) (by norm_num)
  have hQ := baselineQ_eq
  have hM : (baselineMean - 1/2) * (2*log 2) = baselineQ := by unfold baselineQ; ring
  have hp : 0 < 2*log 2 := by positivity
  have hz := log_enclosure_2
  refine ⟨?_,?_,by linarith,by linarith⟩
  · apply (le_of_mul_le_mul_right (a := 2*log 2) · hp)
    linarith [hz.2]
  · apply (le_of_mul_le_mul_right (a := 2*log 2) · hp)
    linarith [hz.1]

theorem certified_tail_margin :
    63556/10^8 < (273024/10^5)*(2*(baselineMean-1636/10^6)-1)-baselineMean
      - 2*(3917801/10^6)*(1636/10^6) :=
  Certificate.tail_margin (by linarith [baseline_constant_bounds.1])

end Frankl
