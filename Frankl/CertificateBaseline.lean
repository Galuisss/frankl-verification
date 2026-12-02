import Frankl.ContactConstants
import Frankl.CertificateCoefficients

namespace Frankl.Certificate

theorem baseline_m_enclosed :
    coefficientMLower ≤ baselineMean ∧ baselineMean ≤ coefficientMUpper := by
  exact ⟨baseline_constant_bounds.1, baseline_constant_bounds.2.1⟩

theorem baseline_Q_enclosed :
    coefficientQLower ≤ baselineQ ∧ baselineQ ≤ coefficientQUpper := by
  exact ⟨baseline_constant_bounds.2.2.1, baseline_constant_bounds.2.2.2⟩

end Frankl.Certificate
