import Frankl.RankPlane

namespace Frankl.Plane

/-- Two terms in a supporting plane depend on the chosen mean. The features
are evaluated at the actual mean s; changing the reference from s to s₀
changes the bound by this explicit affine expression. -/
theorem change_reference (P : Plane) (m s s₀ Q z lam mu w a b e d t E N A A₂ T B : ℝ) :
    (∑ i : Fin 11, P.coeff m s Q z lam mu w a b i * ![1,s,e,t,d,E+8,N+8,A,A₂,T,B] i) =
    (∑ i : Fin 11, P.coeff m s₀ Q z lam mu w a b i * ![1,s,e,t,d,E+8,N+8,A,A₂,T,B] i) +
      (2*(lam+mu)*e-P.M)*(s-s₀) := by
  simp [coeff, Fin.sum_univ_succ]
  ring

/-- The same rank plane applies to unequal means above s₀. -/
theorem uniform_mean_correction (P : Plane) {e z s s₀ lam mu : ℝ}
    (hM : P.M ≤ 2*z*(lam+mu)) (he : z ≤ e) (hpos : 0 ≤ lam+mu) (hs : s₀ ≤ s) :
    0 ≤ (2*(lam+mu)*e-P.M)*(s-s₀) := by
  apply mul_nonneg _ (sub_nonneg.mpr hs)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) hpos]

/-- Explicit slack when the actual absence mean falls slightly below s₀. -/
theorem uniform_mean_slack (P : Plane) {e s s₀ : ℝ}
    (hl : -120 ≤ P.M) (hu : P.M ≤ 2260333/10^6) (he : 17/100 ≤ e) (he' : e ≤ 1)
    (hs : s₀ - 1/10^9 ≤ s) :
    -(134/10^9) ≤ (2*(273024/10^5 + 3917801/10^6)*e-P.M)*(s-s₀) := by
  have h₁ : 0 ≤ 2*(273024/10^5 + 3917801/10^6)*e-P.M := by linarith
  have h₂ : 2*(273024/10^5 + 3917801/10^6)*e-P.M ≤ 134 := by linarith
  nlinarith [mul_nonneg h₁ (show 0 ≤ s-s₀+1/10^9 by linarith)]

end Frankl.Plane
