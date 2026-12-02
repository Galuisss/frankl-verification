import Frankl.AtomReduction
import Frankl.CertificateFeatureSound

namespace Frankl.CertificateFeature
open Numerics

/-- One closed integer check covers every real input on the recorded segment,
with the response formula used on that side of any discontinuity. -/
theorem atom_leaf {a : Fin featureAtomCount} {l r : ℚ}
    (h : checkFeatureBounds (atomSpan a) l r (atomLower a) (atomUpper a) = true) :
    SpanFeatureBounds (atomOwner a) (atomSpan a) l r := by
  intro x _ hx hm harc j
  exact checkFeatureBounds_span_sound hx hm harc h j

end Frankl.CertificateFeature
