import Frankl.FeatureReduction
import Frankl.BudgetRealFamily

namespace Frankl
open Real Set
noncomputable section

theorem universal_of_planes (hp : MeanPlaneBounds)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Numerics.CalibratedAt x y)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      amplitude x*amplitude y ≤ gainWeight*binEntropy (jointInput arcResponse x y)-deficit x y) :
    cStar+1636/10^6+1/10^9 ≤ cUC := by
  apply le_cUC_of_forall
  intro n F hF hn
  have H := family_frequency_gt_of_comparisons (paperComparisons hp hc ha)
    (show 1-(baselineMean-1636/10^6)+1/10^9 < 1 by linarith [baseline_constant_bounds.1]) F hF hn
  unfold baselineMean at H
  linarith

theorem cStar_threshold_decimal :
    (38452125996679/10^14:ℝ) < cStar+1636/10^6 := by
  have h := baseline_constant_bounds.2.1
  unfold baselineMean at h
  linarith

end
end Frankl
