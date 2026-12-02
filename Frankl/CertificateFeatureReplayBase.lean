import Frankl.FeatureComponents
import Frankl.CertificateFeatureLift

namespace Frankl.CertificateFeature

/-- The real feature enclosure associated with one typed atom. -/
def AtomReplayed (i : ℕ) : Prop :=
  ∀ h : i < featureAtomCount, Numerics.SpanFeatureBounds (atomOwner ⟨i,h⟩)
    (atomSpan ⟨i,h⟩) (atomLeft ⟨i,h⟩) (atomRight ⟨i,h⟩)

end Frankl.CertificateFeature
