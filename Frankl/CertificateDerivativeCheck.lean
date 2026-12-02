import Frankl.FeatureResidualBoxes
import Frankl.CertificateFeatureCache

namespace Frankl.CertificateFeature
open Numerics Numerics.Box

/-- Derivatives of the residual feature, its numerator, and the arc gap. -/
def derivativeBox (kind : Fin 3) (a b : ℚ) : Box :=
  if kind.val=0 then residualFeatureSlopeBox a b
  else if kind.val=1 then residualSlopeBox a b
  else (point 2).times (contactBox (endpoints a b))

end Frankl.CertificateFeature
