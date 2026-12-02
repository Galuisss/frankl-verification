import Frankl.FeatureResidualBoxes
import Frankl.FeatureComponents

/-! Component rules for certified monotone feature intervals. -/

namespace Frankl.CertificateFeature
open Numerics Numerics.Box Certificate Set

theorem checked_residual_region_component {owner : Fin 26161} {s : ℕ} {a b : ℚ}
    {increasing : Bool} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hmono : BoolMonotoneOn residualFeature (a:ℝ) b increasing)
    (hc : checkResidualBox (residualFeatureMonotoneBox increasing a b)
      (coarseLower owner 4) (coarseUpper owner 4)=true) :
    SpanFeatureComponent owner s a b 4 := by
  intro x hu hx hm harc
  simpa [features] using
    checkResidualBox_sound (residualFeatureMonotoneBox_sound_of_monotone ha hb hx hmono) hc

theorem checked_baseline_amplitude_region_component {owner : Fin 26161} {s : ℕ} {a b : ℚ}
    {increasing : Bool} (ha : 0 ≤ a) (hb : b ≤ 1) (hbase : spanPiece s=.baseline) (hs : ¬arcSpan s)
    (hmono : BoolMonotoneOn residualNumerator (a:ℝ) b increasing)
    (hc : checkResidualBox (baselineAmplitudeMonotoneBox increasing a b)
      (coarseLower owner 10) (coarseUpper owner 10)=true) :
    SpanFeatureComponent owner s a b 10 := by
  intro x hu hx hm harc
  rw [hbase] at hm
  have hn : x ∉ arcBand := fun h => hs (harc.mpr h)
  simpa [features] using checkResidualBox_sound
    (baselineAmplitudeMonotoneBox_sound_of_monotone ha hb hx hm hn hmono) hc

theorem checked_arc_amplitude_region_component {owner : Fin 26161} {s : ℕ} {a b : ℚ}
    {increasing : Bool} (ha : 0 ≤ a) (hb : b ≤ 1) (hs : arcSpan s)
    (hmono : BoolMonotoneOn (fun x => baselineQ-deficit x x) (a:ℝ) b increasing)
    (hc : checkResidualBox (arcAmplitudeMonotoneBox increasing a b)
      (coarseLower owner 10) (coarseUpper owner 10)=true) :
    SpanFeatureComponent owner s a b 10 := by
  intro x hu hx hm harc
  simpa [features] using checkResidualBox_sound
    (arcAmplitudeMonotoneBox_sound_of_monotone ha hb hx (harc.mp hs) hmono) hc

end Frankl.CertificateFeature
