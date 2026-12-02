import Frankl.FeatureReduction
import Frankl.CertificateMembership

namespace Frankl
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The actual mean multipliers also have a common lower bound, needed to
keep the strict slack when moving the frequency threshold. -/
theorem catalogue_mean_lower :
    ∀ (r : Fin 25) (c : Fin 173), (-120000000:ℤ) ≤ (certificateCatalogue r c).parameters.mean := by
  decide +kernel

theorem checked_rank_planes (h : CoarseFeatureBounds) : MeanPlaneBounds :=
  plane_bounds_of_catalogue certificateCatalogue (fun r c _ hr => certificateCatalogue_membership r c hr)
    catalogue_mean_lower h

end Frankl
