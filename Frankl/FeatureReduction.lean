import Frankl.MainAnalytic
import Frankl.FeatureBounds
import Frankl.CertificateBaseline

namespace Frankl
open Real Set Certificate Numerics
noncomputable section

theorem plane_bounds_of_catalogue
    (catalogue : (r : Fin 25) → (c : Fin 173) → CellCertificate r c)
    (members : ∀ r c, ∀ row ∈ packedRecords 768 (catalogue r c).rows (catalogue r c).data,
      ∃ b : Fin 26161, row = coarseRecord b)
    (hM : ∀ r c, (-120000000:ℤ) ≤ (catalogue r c).parameters.mean)
    (hbox : CoarseFeatureBounds) : MeanPlaneBounds := by
  intro r c
  let cert := catalogue r c
  refine ⟨cert.parameters.toPlane,(ParameterIntegers.feasible cert.parameters_valid),?_,?_,?_⟩
  · change -120 ≤ (cert.parameters.mean:ℝ)/10^6
    have H : (-120000000:ℝ) ≤ cert.parameters.mean := by exact_mod_cast hM r c
    linarith
  · change (cert.parameters.mean:ℝ)/10^6 ≤ 2260333/10^6
    exact div_le_div_of_nonneg_right (by exact_mod_cast cert.parameters_valid.1) (by norm_num)
  · intro x hx
    obtain ⟨i,hi,hcompat⟩ := exists_compatible hx
    apply cert.dot_lower baseline_m_enclosed baseline_Q_enclosed hi
    intro row hr hlo hhi j
    obtain ⟨b,rfl⟩ := members r c row hr
    have H := hbox b i hi hlo hhi x hx hcompat j
    simpa only [coarseLower_cast,coarseUpper_cast] using H

end
end Frankl
