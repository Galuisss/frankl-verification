import Frankl.AtomCertificate
import Frankl.CertificateFeatureReplay
import Frankl.UniversalCertificate
import Frankl.ArbitraryGround
import Frankl.EntropyEquivalence
import Frankl.MeasureRankInfimum
import Frankl.Decimal

namespace Frankl
open Finset Real

/-- Every real point is enclosed by the checked eleven-feature certificate. -/
theorem certifiedFeatureBounds : CoarseFeatureBounds :=
  CertificateFeature.coarse_feature_bounds_of_replay CertificateFeature.atom_feature_bounds

/-- Uniform margin above the printed threshold. -/
theorem cUC_frequency_margin : cStar+1636/10^6+1/10^9 ≤ cUC :=
  frequency_margin_of_feature_bounds certifiedFeatureBounds

/-- The strict lower bound on the optimal universal frequency. -/
theorem cUC_gt_cStar_add_001636 : cStar+1636/10^6 < cUC :=
  strict_frequency_of_feature_bounds certifiedFeatureBounds

/-- A frequent element in the original family, whose members may be infinite sets. -/
theorem frequent_element {α : Type*} (F : Finset (Set α))
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hn : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ cStar+1636/10^6 < setFrequency F x := by
  obtain ⟨x,hx,hp⟩ := exists_setFrequency_ge_cUC F hF hn
  exact ⟨x,hx,cUC_gt_cStar_add_001636.trans_le hp⟩

/-- The elementwise bound for a finite family of finite sets. -/
theorem frequent_element_finset {α : Type*} [DecidableEq α] {F : Family α}
    (hF : UnionClosed F) (hn : HasNonempty F) :
    ∃ x ∈ support F, cStar+1636/10^6 < frequency F x := by
  obtain ⟨x,hx,he⟩ := exists_frequency_eq_max hn
  refine ⟨x,hx,?_⟩
  rw [he]
  exact cUC_gt_cStar_add_001636.trans_le (cUC_le_maxFrequency hF hn)

/-- Entropy increases under a coupling at the frequency threshold of the paper. -/
theorem entropy_increasing_coupling : StrictUnionEntropyProperty (cStar+1636/10^6) := by
  apply frequency_bound_implies_union_entropy
  exact fun _ _ hu hn => cUC_gt_cStar_add_001636.le.trans (cUC_le_maxFrequency hu hn)

/-- The certified trapezoidal bound for the infimum over Borel posterior laws. -/
theorem finite_rank_certificate :
    (∀ r : Fin 25, Certificate.rankLower r ≤ measureRankInfimum ((r:ℝ)/24) rankReferenceMean) ∧
      4/10^7 < (∑ j ∈ range 24, (measureRankInfimum ((j:ℝ)/24) rankReferenceMean +
        measureRankInfimum (((j+1:ℕ):ℝ)/24) rankReferenceMean))/(2*24) :=
  measureRankInfimum_finite_certificate certifiedFeatureBounds

/-- Theorem 1 with the contact root given by its defining equation. -/
theorem frankl_frequency_bound {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (he : (1-r)*log (1-r)+r*log (1+r)=0) :
    1/2-(1-r)*log (1+r)/(2*log 2)+1636/10^6 < cUC := by
  have hc := contactRoot_mem
  norm_num [contactLo,contactHi] at hc
  have h := contact_root_unique hr ⟨by linarith [hc.1],by linarith [hc.2]⟩ he contactRoot_eq_zero
  rw [h]
  exact cUC_gt_cStar_add_001636

end Frankl
