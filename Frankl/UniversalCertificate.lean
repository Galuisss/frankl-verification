import Frankl.ArcFinal
import Frankl.CheckedCatalogue
import Frankl.Universal

namespace Frankl

theorem frequency_margin_of_feature_bounds (h : CoarseFeatureBounds) :
    cStar+1636/10^6+1/10^9 ≤ cUC :=
  universal_of_planes (checked_rank_planes h)
    (fun _ hx _ hy => calibrated_product hx hy) (fun _ hx _ hy => arc_minorant hx hy)

theorem strict_frequency_of_feature_bounds (h : CoarseFeatureBounds) :
    cStar+1636/10^6 < cUC := by
  linarith only [frequency_margin_of_feature_bounds h]

end Frankl
