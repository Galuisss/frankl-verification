import Frankl.FeatureTree
import Frankl.FeatureTreeCells

namespace Frankl.CertificateFeature

/-- The checked forest passes each verified atom enclosure to every
overlapping record in the 25-rank catalogue. -/
theorem coarse_feature_bounds_of_replay (h : AtomFeatureBounds) : CoarseFeatureBounds :=
  coarse_of_tree_replay all_tree_nodes h

end Frankl.CertificateFeature
