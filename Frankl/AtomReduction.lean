import Frankl.AtomGeometry
import Frankl.CertificateFeatureAtoms

namespace Frankl.CertificateFeature
open Numerics Certificate

/-- The replay theorem required on the disjoint atomic intervals. -/
def AtomFeatureBounds : Prop :=
  ∀ a : Fin featureAtomCount,
    SpanFeatureBounds (atomOwner a) (atomSpan a) (atomLeft a) (atomRight a)

end Frankl.CertificateFeature
