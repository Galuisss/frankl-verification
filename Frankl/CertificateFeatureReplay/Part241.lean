import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part241
import Frankl.CertificateFeatureReplay.Part239
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7712_0_0j0 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t0
private theorem n7712_0_0j1 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t1
private theorem n7712_0_0j2 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t2
private theorem n7712_0_0j3 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t3
private theorem n7712_0_0j5 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t5
private theorem n7712_0_0j6 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7712_0_0v (fun _ => activeSpan132) n7712_0_0t6
private theorem n7712_0_0j7 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t7
private theorem n7712_0_0j8 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t8
private theorem n7712_0_0j9 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7712_0_0v (by simp) n7712_0_0t9
private theorem n7712_0_0j4 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7712_valid endpointValue7713_valid endpointPass7712_4
private theorem n7712_0_0j10 : SpanFeatureComponent (atomOwner ⟨7712,by decide⟩) 132 (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) (⟨138973157,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7712_valid endpointValue7713_valid endpointPass7712_10
theorem atomReplay7712 : Numerics.SpanFeatureBounds (atomOwner ⟨7712,by decide⟩) (atomSpan ⟨7712,by decide⟩) (atomLeft ⟨7712,by decide⟩) (atomRight ⟨7712,by decide⟩) := by
  have hs : atomSpan ⟨7712,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7712,by decide⟩ = (⟨30017760463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7712,by decide⟩ = (⟨138973157,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7712_0_0j0
  · exact n7712_0_0j1
  · exact n7712_0_0j2
  · exact n7712_0_0j3
  · exact n7712_0_0j4
  · exact n7712_0_0j5
  · exact n7712_0_0j6
  · exact n7712_0_0j7
  · exact n7712_0_0j8
  · exact n7712_0_0j9
  · exact n7712_0_0j10
private theorem n7713_0_0j0 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t0
private theorem n7713_0_0j1 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t1
private theorem n7713_0_0j2 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t2
private theorem n7713_0_0j3 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t3
private theorem n7713_0_0j5 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t5
private theorem n7713_0_0j6 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7713_0_0v (fun _ => activeSpan132) n7713_0_0t6
private theorem n7713_0_0j7 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t7
private theorem n7713_0_0j8 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t8
private theorem n7713_0_0j9 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7713_0_0v (by simp) n7713_0_0t9
private theorem n7713_0_0j4 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7713_valid endpointValue7714_valid endpointPass7713_4
private theorem n7713_0_0j10 : SpanFeatureComponent (atomOwner ⟨7713,by decide⟩) 132 (⟨138973157,209715200,by decide,by decide⟩ : ℚ) (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7713_valid endpointValue7714_valid endpointPass7713_10
theorem atomReplay7713 : Numerics.SpanFeatureBounds (atomOwner ⟨7713,by decide⟩) (atomSpan ⟨7713,by decide⟩) (atomLeft ⟨7713,by decide⟩) (atomRight ⟨7713,by decide⟩) := by
  have hs : atomSpan ⟨7713,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7713,by decide⟩ = (⟨138973157,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7713,by decide⟩ = (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7713_0_0j0
  · exact n7713_0_0j1
  · exact n7713_0_0j2
  · exact n7713_0_0j3
  · exact n7713_0_0j4
  · exact n7713_0_0j5
  · exact n7713_0_0j6
  · exact n7713_0_0j7
  · exact n7713_0_0j8
  · exact n7713_0_0j9
  · exact n7713_0_0j10
private theorem n7714_0_0j0 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t0
private theorem n7714_0_0j1 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t1
private theorem n7714_0_0j2 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t2
private theorem n7714_0_0j3 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t3
private theorem n7714_0_0j5 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t5
private theorem n7714_0_0j6 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7714_0_0v (fun _ => activeSpan132) n7714_0_0t6
private theorem n7714_0_0j7 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t7
private theorem n7714_0_0j8 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t8
private theorem n7714_0_0j9 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7714_0_0v (by simp) n7714_0_0t9
private theorem n7714_0_0j4 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7714_valid endpointValue7715_valid endpointPass7714_4
private theorem n7714_0_0j10 : SpanFeatureComponent (atomOwner ⟨7714,by decide⟩) 132 (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) (⟨93809639,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7714_valid endpointValue7715_valid endpointPass7714_10
theorem atomReplay7714 : Numerics.SpanFeatureBounds (atomOwner ⟨7714,by decide⟩) (atomSpan ⟨7714,by decide⟩) (atomLeft ⟨7714,by decide⟩) (atomRight ⟨7714,by decide⟩) := by
  have hs : atomSpan ⟨7714,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7714,by decide⟩ = (⟨30018643253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7714,by decide⟩ = (⟨93809639,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7714_0_0j0
  · exact n7714_0_0j1
  · exact n7714_0_0j2
  · exact n7714_0_0j3
  · exact n7714_0_0j4
  · exact n7714_0_0j5
  · exact n7714_0_0j6
  · exact n7714_0_0j7
  · exact n7714_0_0j8
  · exact n7714_0_0j9
  · exact n7714_0_0j10
private theorem n7715_0_0j0 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t0
private theorem n7715_0_0j1 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t1
private theorem n7715_0_0j2 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t2
private theorem n7715_0_0j3 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t3
private theorem n7715_0_0j5 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t5
private theorem n7715_0_0j6 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7715_0_0v (fun _ => activeSpan132) n7715_0_0t6
private theorem n7715_0_0j7 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t7
private theorem n7715_0_0j8 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t8
private theorem n7715_0_0j9 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7715_0_0v (by simp) n7715_0_0t9
private theorem n7715_0_0j4 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7715_valid endpointValue7716_valid endpointPass7715_4
private theorem n7715_0_0j10 : SpanFeatureComponent (atomOwner ⟨7715,by decide⟩) 132 (⟨93809639,141557760,by decide,by decide⟩ : ℚ) (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7715_valid endpointValue7716_valid endpointPass7715_10
theorem atomReplay7715 : Numerics.SpanFeatureBounds (atomOwner ⟨7715,by decide⟩) (atomSpan ⟨7715,by decide⟩) (atomLeft ⟨7715,by decide⟩) (atomRight ⟨7715,by decide⟩) := by
  have hs : atomSpan ⟨7715,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7715,by decide⟩ = (⟨93809639,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7715,by decide⟩ = (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7715_0_0j0
  · exact n7715_0_0j1
  · exact n7715_0_0j2
  · exact n7715_0_0j3
  · exact n7715_0_0j4
  · exact n7715_0_0j5
  · exact n7715_0_0j6
  · exact n7715_0_0j7
  · exact n7715_0_0j8
  · exact n7715_0_0j9
  · exact n7715_0_0j10
private theorem n7716_0_0j0 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t0
private theorem n7716_0_0j1 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t1
private theorem n7716_0_0j2 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t2
private theorem n7716_0_0j3 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t3
private theorem n7716_0_0j5 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t5
private theorem n7716_0_0j6 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7716_0_0v (fun _ => activeSpan132) n7716_0_0t6
private theorem n7716_0_0j7 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t7
private theorem n7716_0_0j8 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t8
private theorem n7716_0_0j9 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7716_0_0v (by simp) n7716_0_0t9
private theorem n7716_0_0j4 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7716_valid endpointValue7717_valid endpointPass7716_4
private theorem n7716_0_0j10 : SpanFeatureComponent (atomOwner ⟨7716,by decide⟩) 132 (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7716_valid endpointValue7717_valid endpointPass7716_10
theorem atomReplay7716 : Numerics.SpanFeatureBounds (atomOwner ⟨7716,by decide⟩) (atomSpan ⟨7716,by decide⟩) (atomLeft ⟨7716,by decide⟩) (atomRight ⟨7716,by decide⟩) := by
  have hs : atomSpan ⟨7716,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7716,by decide⟩ = (⟨1111834281,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7716,by decide⟩ = (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7716_0_0j0
  · exact n7716_0_0j1
  · exact n7716_0_0j2
  · exact n7716_0_0j3
  · exact n7716_0_0j4
  · exact n7716_0_0j5
  · exact n7716_0_0j6
  · exact n7716_0_0j7
  · exact n7716_0_0j8
  · exact n7716_0_0j9
  · exact n7716_0_0j10
private theorem n7717_0_0j0 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t0
private theorem n7717_0_0j1 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t1
private theorem n7717_0_0j2 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t2
private theorem n7717_0_0j3 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t3
private theorem n7717_0_0j5 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t5
private theorem n7717_0_0j6 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7717_0_0v (fun _ => activeSpan132) n7717_0_0t6
private theorem n7717_0_0j7 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t7
private theorem n7717_0_0j8 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t8
private theorem n7717_0_0j9 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7717_0_0v (by simp) n7717_0_0t9
private theorem n7717_0_0j4 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7717_valid endpointValue7718_valid endpointPass7717_4
private theorem n7717_0_0j10 : SpanFeatureComponent (atomOwner ⟨7717,by decide⟩) 132 (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7717_valid endpointValue7718_valid endpointPass7717_10
theorem atomReplay7717 : Numerics.SpanFeatureBounds (atomOwner ⟨7717,by decide⟩) (atomSpan ⟨7717,by decide⟩) (atomLeft ⟨7717,by decide⟩) (atomRight ⟨7717,by decide⟩) := by
  have hs : atomSpan ⟨7717,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7717,by decide⟩ = (⟨3752495821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7717,by decide⟩ = (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7717_0_0j0
  · exact n7717_0_0j1
  · exact n7717_0_0j2
  · exact n7717_0_0j3
  · exact n7717_0_0j4
  · exact n7717_0_0j5
  · exact n7717_0_0j6
  · exact n7717_0_0j7
  · exact n7717_0_0j8
  · exact n7717_0_0j9
  · exact n7717_0_0j10
private theorem n7718_0_0j0 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t0
private theorem n7718_0_0j1 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t1
private theorem n7718_0_0j2 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t2
private theorem n7718_0_0j3 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t3
private theorem n7718_0_0j5 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t5
private theorem n7718_0_0j6 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7718_0_0v (fun _ => activeSpan132) n7718_0_0t6
private theorem n7718_0_0j7 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t7
private theorem n7718_0_0j8 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t8
private theorem n7718_0_0j9 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7718_0_0v (by simp) n7718_0_0t9
private theorem n7718_0_0j4 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7718_valid endpointValue7719_valid endpointPass7718_4
private theorem n7718_0_0j10 : SpanFeatureComponent (atomOwner ⟨7718,by decide⟩) 132 (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) (⟨2171647,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7718_valid endpointValue7719_valid endpointPass7718_10
theorem atomReplay7718 : Numerics.SpanFeatureBounds (atomOwner ⟨7718,by decide⟩) (atomSpan ⟨7718,by decide⟩) (atomLeft ⟨7718,by decide⟩) (atomRight ⟨7718,by decide⟩) := by
  have hs : atomSpan ⟨7718,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7718,by decide⟩ = (⟨30020407417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7718,by decide⟩ = (⟨2171647,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7718_0_0j0
  · exact n7718_0_0j1
  · exact n7718_0_0j2
  · exact n7718_0_0j3
  · exact n7718_0_0j4
  · exact n7718_0_0j5
  · exact n7718_0_0j6
  · exact n7718_0_0j7
  · exact n7718_0_0j8
  · exact n7718_0_0j9
  · exact n7718_0_0j10
private theorem n7719_0_0j0 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t0
private theorem n7719_0_0j1 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t1
private theorem n7719_0_0j2 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t2
private theorem n7719_0_0j3 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t3
private theorem n7719_0_0j5 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t5
private theorem n7719_0_0j6 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7719_0_0v (fun _ => activeSpan132) n7719_0_0t6
private theorem n7719_0_0j7 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t7
private theorem n7719_0_0j8 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t8
private theorem n7719_0_0j9 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7719_0_0v (by simp) n7719_0_0t9
private theorem n7719_0_0j4 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7719_valid endpointValue7720_valid endpointPass7719_4
private theorem n7719_0_0j10 : SpanFeatureComponent (atomOwner ⟨7719,by decide⟩) 132 (⟨2171647,3276800,by decide,by decide⟩ : ℚ) (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7719_valid endpointValue7720_valid endpointPass7719_10
theorem atomReplay7719 : Numerics.SpanFeatureBounds (atomOwner ⟨7719,by decide⟩) (atomSpan ⟨7719,by decide⟩) (atomLeft ⟨7719,by decide⟩) (atomRight ⟨7719,by decide⟩) := by
  have hs : atomSpan ⟨7719,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7719,by decide⟩ = (⟨2171647,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7719,by decide⟩ = (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7719_0_0j0
  · exact n7719_0_0j1
  · exact n7719_0_0j2
  · exact n7719_0_0j3
  · exact n7719_0_0j4
  · exact n7719_0_0j5
  · exact n7719_0_0j6
  · exact n7719_0_0j7
  · exact n7719_0_0j8
  · exact n7719_0_0j9
  · exact n7719_0_0j10
private theorem n7720_0_0j0 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t0
private theorem n7720_0_0j1 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t1
private theorem n7720_0_0j2 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t2
private theorem n7720_0_0j3 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t3
private theorem n7720_0_0j5 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t5
private theorem n7720_0_0j6 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7720_0_0v (fun _ => activeSpan132) n7720_0_0t6
private theorem n7720_0_0j7 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t7
private theorem n7720_0_0j8 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t8
private theorem n7720_0_0j9 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7720_0_0v (by simp) n7720_0_0t9
private theorem n7720_0_0j4 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7720_valid endpointValue7721_valid endpointPass7720_4
private theorem n7720_0_0j10 : SpanFeatureComponent (atomOwner ⟨7720,by decide⟩) 132 (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7720_valid endpointValue7721_valid endpointPass7720_10
theorem atomReplay7720 : Numerics.SpanFeatureBounds (atomOwner ⟨7720,by decide⟩) (atomSpan ⟨7720,by decide⟩) (atomLeft ⟨7720,by decide⟩) (atomRight ⟨7720,by decide⟩) := by
  have hs : atomSpan ⟨7720,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7720,by decide⟩ = (⟨6004257739,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7720,by decide⟩ = (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7720_0_0j0
  · exact n7720_0_0j1
  · exact n7720_0_0j2
  · exact n7720_0_0j3
  · exact n7720_0_0j4
  · exact n7720_0_0j5
  · exact n7720_0_0j6
  · exact n7720_0_0j7
  · exact n7720_0_0j8
  · exact n7720_0_0j9
  · exact n7720_0_0j10
private theorem n7721_0_0j0 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t0
private theorem n7721_0_0j1 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t1
private theorem n7721_0_0j2 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t2
private theorem n7721_0_0j3 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t3
private theorem n7721_0_0j5 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t5
private theorem n7721_0_0j6 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7721_0_0v (fun _ => activeSpan132) n7721_0_0t6
private theorem n7721_0_0j7 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t7
private theorem n7721_0_0j8 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t8
private theorem n7721_0_0j9 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7721_0_0v (by simp) n7721_0_0t9
private theorem n7721_0_0j4 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7721_valid endpointValue7722_valid endpointPass7721_4
private theorem n7721_0_0j10 : SpanFeatureComponent (atomOwner ⟨7721,by decide⟩) 132 (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7721_valid endpointValue7722_valid endpointPass7721_10
theorem atomReplay7721 : Numerics.SpanFeatureBounds (atomOwner ⟨7721,by decide⟩) (atomSpan ⟨7721,by decide⟩) (atomLeft ⟨7721,by decide⟩) (atomRight ⟨7721,by decide⟩) := by
  have hs : atomSpan ⟨7721,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7721,by decide⟩ = (⟨3752716139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7721,by decide⟩ = (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7721_0_0j0
  · exact n7721_0_0j1
  · exact n7721_0_0j2
  · exact n7721_0_0j3
  · exact n7721_0_0j4
  · exact n7721_0_0j5
  · exact n7721_0_0j6
  · exact n7721_0_0j7
  · exact n7721_0_0j8
  · exact n7721_0_0j9
  · exact n7721_0_0j10
private theorem n7722_0_0j0 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t0
private theorem n7722_0_0j1 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t1
private theorem n7722_0_0j2 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t2
private theorem n7722_0_0j3 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t3
private theorem n7722_0_0j5 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t5
private theorem n7722_0_0j6 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7722_0_0v (fun _ => activeSpan132) n7722_0_0t6
private theorem n7722_0_0j7 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t7
private theorem n7722_0_0j8 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t8
private theorem n7722_0_0j9 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7722_0_0v (by simp) n7722_0_0t9
private theorem n7722_0_0j4 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7722_valid endpointValue7723_valid endpointPass7722_4
private theorem n7722_0_0j10 : SpanFeatureComponent (atomOwner ⟨7722,by decide⟩) 132 (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) (⟨469103273,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7722_valid endpointValue7723_valid endpointPass7722_10
theorem atomReplay7722 : Numerics.SpanFeatureBounds (atomOwner ⟨7722,by decide⟩) (atomSpan ⟨7722,by decide⟩) (atomLeft ⟨7722,by decide⟩) (atomRight ⟨7722,by decide⟩) := by
  have hs : atomSpan ⟨7722,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7722,by decide⟩ = (⟨1111932199,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7722,by decide⟩ = (⟨469103273,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7722_0_0j0
  · exact n7722_0_0j1
  · exact n7722_0_0j2
  · exact n7722_0_0j3
  · exact n7722_0_0j4
  · exact n7722_0_0j5
  · exact n7722_0_0j6
  · exact n7722_0_0j7
  · exact n7722_0_0j8
  · exact n7722_0_0j9
  · exact n7722_0_0j10
private theorem n7723_0_0j0 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t0
private theorem n7723_0_0j1 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t1
private theorem n7723_0_0j2 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t2
private theorem n7723_0_0j3 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t3
private theorem n7723_0_0j5 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t5
private theorem n7723_0_0j6 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7723_0_0v (fun _ => activeSpan132) n7723_0_0t6
private theorem n7723_0_0j7 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t7
private theorem n7723_0_0j8 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t8
private theorem n7723_0_0j9 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7723_0_0v (by simp) n7723_0_0t9
private theorem n7723_0_0j4 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7723_valid endpointValue7724_valid endpointPass7723_4
private theorem n7723_0_0j10 : SpanFeatureComponent (atomOwner ⟨7723,by decide⟩) 132 (⟨469103273,707788800,by decide,by decide⟩ : ℚ) (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7723_valid endpointValue7724_valid endpointPass7723_10
theorem atomReplay7723 : Numerics.SpanFeatureBounds (atomOwner ⟨7723,by decide⟩) (atomSpan ⟨7723,by decide⟩) (atomLeft ⟨7723,by decide⟩) (atomRight ⟨7723,by decide⟩) := by
  have hs : atomSpan ⟨7723,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7723,by decide⟩ = (⟨469103273,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7723,by decide⟩ = (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7723_0_0j0
  · exact n7723_0_0j1
  · exact n7723_0_0j2
  · exact n7723_0_0j3
  · exact n7723_0_0j4
  · exact n7723_0_0j5
  · exact n7723_0_0j6
  · exact n7723_0_0j7
  · exact n7723_0_0j8
  · exact n7723_0_0j9
  · exact n7723_0_0j10
private theorem n7724_0_0j0 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t0
private theorem n7724_0_0j1 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t1
private theorem n7724_0_0j2 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t2
private theorem n7724_0_0j3 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t3
private theorem n7724_0_0j5 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t5
private theorem n7724_0_0j6 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7724_0_0v (fun _ => activeSpan132) n7724_0_0t6
private theorem n7724_0_0j7 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t7
private theorem n7724_0_0j8 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t8
private theorem n7724_0_0j9 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7724_0_0v (by simp) n7724_0_0t9
private theorem n7724_0_0j4 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7724_valid endpointValue7725_valid endpointPass7724_4
private theorem n7724_0_0j10 : SpanFeatureComponent (atomOwner ⟨7724,by decide⟩) 132 (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) (⟨27799527,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7724_valid endpointValue7725_valid endpointPass7724_10
theorem atomReplay7724 : Numerics.SpanFeatureBounds (atomOwner ⟨7724,by decide⟩) (atomSpan ⟨7724,by decide⟩) (atomLeft ⟨7724,by decide⟩) (atomRight ⟨7724,by decide⟩) := by
  have hs : atomSpan ⟨7724,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7724,by decide⟩ = (⟨30023049403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7724,by decide⟩ = (⟨27799527,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7724_0_0j0
  · exact n7724_0_0j1
  · exact n7724_0_0j2
  · exact n7724_0_0j3
  · exact n7724_0_0j4
  · exact n7724_0_0j5
  · exact n7724_0_0j6
  · exact n7724_0_0j7
  · exact n7724_0_0j8
  · exact n7724_0_0j9
  · exact n7724_0_0j10
private theorem n7725_0_0j0 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t0
private theorem n7725_0_0j1 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t1
private theorem n7725_0_0j2 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t2
private theorem n7725_0_0j3 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t3
private theorem n7725_0_0j5 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t5
private theorem n7725_0_0j6 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7725_0_0v (fun _ => activeSpan132) n7725_0_0t6
private theorem n7725_0_0j7 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t7
private theorem n7725_0_0j8 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t8
private theorem n7725_0_0j9 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7725_0_0v (by simp) n7725_0_0t9
private theorem n7725_0_0j4 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7725_valid endpointValue7726_valid endpointPass7725_4
private theorem n7725_0_0j10 : SpanFeatureComponent (atomOwner ⟨7725,by decide⟩) 132 (⟨27799527,41943040,by decide,by decide⟩ : ℚ) (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7725_valid endpointValue7726_valid endpointPass7725_10
theorem atomReplay7725 : Numerics.SpanFeatureBounds (atomOwner ⟨7725,by decide⟩) (atomSpan ⟨7725,by decide⟩) (atomLeft ⟨7725,by decide⟩) (atomRight ⟨7725,by decide⟩) := by
  have hs : atomSpan ⟨7725,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7725,by decide⟩ = (⟨27799527,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7725,by decide⟩ = (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7725_0_0j0
  · exact n7725_0_0j1
  · exact n7725_0_0j2
  · exact n7725_0_0j3
  · exact n7725_0_0j4
  · exact n7725_0_0j5
  · exact n7725_0_0j6
  · exact n7725_0_0j7
  · exact n7725_0_0j8
  · exact n7725_0_0j9
  · exact n7725_0_0j10
private theorem n7726_0_0j0 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t0
private theorem n7726_0_0j1 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t1
private theorem n7726_0_0j2 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t2
private theorem n7726_0_0j3 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t3
private theorem n7726_0_0j5 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t5
private theorem n7726_0_0j6 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7726_0_0v (fun _ => activeSpan132) n7726_0_0t6
private theorem n7726_0_0j7 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t7
private theorem n7726_0_0j8 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t8
private theorem n7726_0_0j9 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7726_0_0v (by simp) n7726_0_0t9
private theorem n7726_0_0j4 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7726_valid endpointValue7727_valid endpointPass7726_4
private theorem n7726_0_0j10 : SpanFeatureComponent (atomOwner ⟨7726,by decide⟩) 132 (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) (⟨916271,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7726_valid endpointValue7727_valid endpointPass7726_10
theorem atomReplay7726 : Numerics.SpanFeatureBounds (atomOwner ⟨7726,by decide⟩) (atomSpan ⟨7726,by decide⟩) (atomLeft ⟨7726,by decide⟩) (atomRight ⟨7726,by decide⟩) := by
  have hs : atomSpan ⟨7726,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7726,by decide⟩ = (⟨30023928737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7726,by decide⟩ = (⟨916271,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7726_0_0j0
  · exact n7726_0_0j1
  · exact n7726_0_0j2
  · exact n7726_0_0j3
  · exact n7726_0_0j4
  · exact n7726_0_0j5
  · exact n7726_0_0j6
  · exact n7726_0_0j7
  · exact n7726_0_0j8
  · exact n7726_0_0j9
  · exact n7726_0_0j10
private theorem n7727_0_0j0 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t0
private theorem n7727_0_0j1 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t1
private theorem n7727_0_0j2 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t2
private theorem n7727_0_0j3 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t3
private theorem n7727_0_0j5 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t5
private theorem n7727_0_0j6 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7727_0_0v (fun _ => activeSpan132) n7727_0_0t6
private theorem n7727_0_0j7 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t7
private theorem n7727_0_0j8 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t8
private theorem n7727_0_0j9 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7727_0_0v (by simp) n7727_0_0t9
private theorem n7727_0_0j4 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7727_valid endpointValue7728_valid endpointPass7727_4
private theorem n7727_0_0j10 : SpanFeatureComponent (atomOwner ⟨7727,by decide⟩) 132 (⟨916271,1382400,by decide,by decide⟩ : ℚ) (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7727_valid endpointValue7728_valid endpointPass7727_10
theorem atomReplay7727 : Numerics.SpanFeatureBounds (atomOwner ⟨7727,by decide⟩) (atomSpan ⟨7727,by decide⟩) (atomLeft ⟨7727,by decide⟩) (atomRight ⟨7727,by decide⟩) := by
  have hs : atomSpan ⟨7727,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7727,by decide⟩ = (⟨916271,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7727,by decide⟩ = (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7727_0_0j0
  · exact n7727_0_0j1
  · exact n7727_0_0j2
  · exact n7727_0_0j3
  · exact n7727_0_0j4
  · exact n7727_0_0j5
  · exact n7727_0_0j6
  · exact n7727_0_0j7
  · exact n7727_0_0j8
  · exact n7727_0_0j9
  · exact n7727_0_0j10
private theorem n7728_0_0j0 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t0
private theorem n7728_0_0j1 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t1
private theorem n7728_0_0j2 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t2
private theorem n7728_0_0j3 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t3
private theorem n7728_0_0j5 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t5
private theorem n7728_0_0j6 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7728_0_0v (fun _ => activeSpan132) n7728_0_0t6
private theorem n7728_0_0j7 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t7
private theorem n7728_0_0j8 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t8
private theorem n7728_0_0j9 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7728_0_0v (by simp) n7728_0_0t9
private theorem n7728_0_0j4 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7728_valid endpointValue7729_valid endpointPass7728_4
private theorem n7728_0_0j10 : SpanFeatureComponent (atomOwner ⟨7728,by decide⟩) 132 (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7728_valid endpointValue7729_valid endpointPass7728_10
theorem atomReplay7728 : Numerics.SpanFeatureBounds (atomOwner ⟨7728,by decide⟩) (atomSpan ⟨7728,by decide⟩) (atomLeft ⟨7728,by decide⟩) (atomRight ⟨7728,by decide⟩) := by
  have hs : atomSpan ⟨7728,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7728,by decide⟩ = (⟨1112029901,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7728,by decide⟩ = (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7728_0_0j0
  · exact n7728_0_0j1
  · exact n7728_0_0j2
  · exact n7728_0_0j3
  · exact n7728_0_0j4
  · exact n7728_0_0j5
  · exact n7728_0_0j6
  · exact n7728_0_0j7
  · exact n7728_0_0j8
  · exact n7728_0_0j9
  · exact n7728_0_0j10
private theorem n7729_0_0j0 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t0
private theorem n7729_0_0j1 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t1
private theorem n7729_0_0j2 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t2
private theorem n7729_0_0j3 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t3
private theorem n7729_0_0j5 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t5
private theorem n7729_0_0j6 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7729_0_0v (fun _ => activeSpan132) n7729_0_0t6
private theorem n7729_0_0j7 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t7
private theorem n7729_0_0j8 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t8
private theorem n7729_0_0j9 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7729_0_0v (by simp) n7729_0_0t9
private theorem n7729_0_0j4 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7729_valid endpointValue7730_valid endpointPass7729_4
private theorem n7729_0_0j10 : SpanFeatureComponent (atomOwner ⟨7729,by decide⟩) 132 (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7729_valid endpointValue7730_valid endpointPass7729_10
theorem atomReplay7729 : Numerics.SpanFeatureBounds (atomOwner ⟨7729,by decide⟩) (atomSpan ⟨7729,by decide⟩) (atomLeft ⟨7729,by decide⟩) (atomRight ⟨7729,by decide⟩) := by
  have hs : atomSpan ⟨7729,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7729,by decide⟩ = (⟨3753155791,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7729,by decide⟩ = (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7729_0_0j0
  · exact n7729_0_0j1
  · exact n7729_0_0j2
  · exact n7729_0_0j3
  · exact n7729_0_0j4
  · exact n7729_0_0j5
  · exact n7729_0_0j6
  · exact n7729_0_0j7
  · exact n7729_0_0j8
  · exact n7729_0_0j9
  · exact n7729_0_0j10
private theorem n7730_0_0j0 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t0
private theorem n7730_0_0j1 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t1
private theorem n7730_0_0j2 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t2
private theorem n7730_0_0j3 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t3
private theorem n7730_0_0j5 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t5
private theorem n7730_0_0j6 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7730_0_0v (fun _ => activeSpan132) n7730_0_0t6
private theorem n7730_0_0j7 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t7
private theorem n7730_0_0j8 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t8
private theorem n7730_0_0j9 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7730_0_0v (by simp) n7730_0_0t9
private theorem n7730_0_0j4 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7730_valid endpointValue7731_valid endpointPass7730_4
private theorem n7730_0_0j10 : SpanFeatureComponent (atomOwner ⟨7730,by decide⟩) 132 (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) (⟨17376229,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7730_valid endpointValue7731_valid endpointPass7730_10
theorem atomReplay7730 : Numerics.SpanFeatureBounds (atomOwner ⟨7730,by decide⟩) (atomSpan ⟨7730,by decide⟩) (atomLeft ⟨7730,by decide⟩) (atomRight ⟨7730,by decide⟩) := by
  have hs : atomSpan ⟨7730,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7730,by decide⟩ = (⟨1201027405,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7730,by decide⟩ = (⟨17376229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7730_0_0j0
  · exact n7730_0_0j1
  · exact n7730_0_0j2
  · exact n7730_0_0j3
  · exact n7730_0_0j4
  · exact n7730_0_0j5
  · exact n7730_0_0j6
  · exact n7730_0_0j7
  · exact n7730_0_0j8
  · exact n7730_0_0j9
  · exact n7730_0_0j10
private theorem n7731_0_0j0 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t0
private theorem n7731_0_0j1 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t1
private theorem n7731_0_0j2 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t2
private theorem n7731_0_0j3 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t3
private theorem n7731_0_0j5 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t5
private theorem n7731_0_0j6 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7731_0_0v (fun _ => activeSpan132) n7731_0_0t6
private theorem n7731_0_0j7 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t7
private theorem n7731_0_0j8 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t8
private theorem n7731_0_0j9 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7731_0_0v (by simp) n7731_0_0t9
private theorem n7731_0_0j4 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7731_valid endpointValue7732_valid endpointPass7731_4
private theorem n7731_0_0j10 : SpanFeatureComponent (atomOwner ⟨7731,by decide⟩) 132 (⟨17376229,26214400,by decide,by decide⟩ : ℚ) (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7731_valid endpointValue7732_valid endpointPass7731_10
theorem atomReplay7731 : Numerics.SpanFeatureBounds (atomOwner ⟨7731,by decide⟩) (atomSpan ⟨7731,by decide⟩) (atomLeft ⟨7731,by decide⟩) (atomRight ⟨7731,by decide⟩) := by
  have hs : atomSpan ⟨7731,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7731,by decide⟩ = (⟨17376229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7731,by decide⟩ = (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7731_0_0j0
  · exact n7731_0_0j1
  · exact n7731_0_0j2
  · exact n7731_0_0j3
  · exact n7731_0_0j4
  · exact n7731_0_0j5
  · exact n7731_0_0j6
  · exact n7731_0_0j7
  · exact n7731_0_0j8
  · exact n7731_0_0j9
  · exact n7731_0_0j10
private theorem n7732_0_0j0 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t0
private theorem n7732_0_0j1 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t1
private theorem n7732_0_0j2 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t2
private theorem n7732_0_0j3 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t3
private theorem n7732_0_0j5 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t5
private theorem n7732_0_0j6 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7732_0_0v (fun _ => activeSpan132) n7732_0_0t6
private theorem n7732_0_0j7 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t7
private theorem n7732_0_0j8 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t8
private theorem n7732_0_0j9 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7732_0_0v (by simp) n7732_0_0t9
private theorem n7732_0_0j4 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7732_valid endpointValue7733_valid endpointPass7732_4
private theorem n7732_0_0j10 : SpanFeatureComponent (atomOwner ⟨7732,by decide⟩) 132 (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7732_valid endpointValue7733_valid endpointPass7732_10
theorem atomReplay7732 : Numerics.SpanFeatureBounds (atomOwner ⟨7732,by decide⟩) (atomSpan ⟨7732,by decide⟩) (atomLeft ⟨7732,by decide⟩) (atomRight ⟨7732,by decide⟩) := by
  have hs : atomSpan ⟨7732,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7732,by decide⟩ = (⟨30026562083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7732,by decide⟩ = (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7732_0_0j0
  · exact n7732_0_0j1
  · exact n7732_0_0j2
  · exact n7732_0_0j3
  · exact n7732_0_0j4
  · exact n7732_0_0j5
  · exact n7732_0_0j6
  · exact n7732_0_0j7
  · exact n7732_0_0j8
  · exact n7732_0_0j9
  · exact n7732_0_0j10
private theorem n7733_0_0j0 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t0
private theorem n7733_0_0j1 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t1
private theorem n7733_0_0j2 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t2
private theorem n7733_0_0j3 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t3
private theorem n7733_0_0j5 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t5
private theorem n7733_0_0j6 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7733_0_0v (fun _ => activeSpan132) n7733_0_0t6
private theorem n7733_0_0j7 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t7
private theorem n7733_0_0j8 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t8
private theorem n7733_0_0j9 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7733_0_0v (by simp) n7733_0_0t9
private theorem n7733_0_0j4 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7733_valid endpointValue7734_valid endpointPass7733_4
private theorem n7733_0_0j10 : SpanFeatureComponent (atomOwner ⟨7733,by decide⟩) 132 (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7733_valid endpointValue7734_valid endpointPass7733_10
theorem atomReplay7733 : Numerics.SpanFeatureBounds (atomOwner ⟨7733,by decide⟩) (atomSpan ⟨7733,by decide⟩) (atomLeft ⟨7733,by decide⟩) (atomRight ⟨7733,by decide⟩) := by
  have hs : atomSpan ⟨7733,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7733,by decide⟩ = (⟨3753375029,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7733,by decide⟩ = (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7733_0_0j0
  · exact n7733_0_0j1
  · exact n7733_0_0j2
  · exact n7733_0_0j3
  · exact n7733_0_0j4
  · exact n7733_0_0j5
  · exact n7733_0_0j6
  · exact n7733_0_0j7
  · exact n7733_0_0j8
  · exact n7733_0_0j9
  · exact n7733_0_0j10
private theorem n7734_0_0j0 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t0
private theorem n7734_0_0j1 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t1
private theorem n7734_0_0j2 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t2
private theorem n7734_0_0j3 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t3
private theorem n7734_0_0j5 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t5
private theorem n7734_0_0j6 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7734_0_0v (fun _ => activeSpan132) n7734_0_0t6
private theorem n7734_0_0j7 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t7
private theorem n7734_0_0j8 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t8
private theorem n7734_0_0j9 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7734_0_0v (by simp) n7734_0_0t9
private theorem n7734_0_0j4 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7734_valid endpointValue7735_valid endpointPass7734_4
private theorem n7734_0_0j10 : SpanFeatureComponent (atomOwner ⟨7734,by decide⟩) 132 (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) (⟨11729639,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7734_valid endpointValue7735_valid endpointPass7734_10
theorem atomReplay7734 : Numerics.SpanFeatureBounds (atomOwner ⟨7734,by decide⟩) (atomSpan ⟨7734,by decide⟩) (atomLeft ⟨7734,by decide⟩) (atomRight ⟨7734,by decide⟩) := by
  have hs : atomSpan ⟨7734,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7734,by decide⟩ = (⟨1112127339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7734,by decide⟩ = (⟨11729639,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7734_0_0j0
  · exact n7734_0_0j1
  · exact n7734_0_0j2
  · exact n7734_0_0j3
  · exact n7734_0_0j4
  · exact n7734_0_0j5
  · exact n7734_0_0j6
  · exact n7734_0_0j7
  · exact n7734_0_0j8
  · exact n7734_0_0j9
  · exact n7734_0_0j10
private theorem n7735_0_0j0 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t0
private theorem n7735_0_0j1 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t1
private theorem n7735_0_0j2 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t2
private theorem n7735_0_0j3 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t3
private theorem n7735_0_0j5 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t5
private theorem n7735_0_0j6 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7735_0_0v (fun _ => activeSpan132) n7735_0_0t6
private theorem n7735_0_0j7 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t7
private theorem n7735_0_0j8 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t8
private theorem n7735_0_0j9 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7735_0_0v (by simp) n7735_0_0t9
private theorem n7735_0_0j4 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7735_valid endpointValue7736_valid endpointPass7735_4
private theorem n7735_0_0j10 : SpanFeatureComponent (atomOwner ⟨7735,by decide⟩) 132 (⟨11729639,17694720,by decide,by decide⟩ : ℚ) (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7735_valid endpointValue7736_valid endpointPass7735_10
theorem atomReplay7735 : Numerics.SpanFeatureBounds (atomOwner ⟨7735,by decide⟩) (atomSpan ⟨7735,by decide⟩) (atomLeft ⟨7735,by decide⟩) (atomRight ⟨7735,by decide⟩) := by
  have hs : atomSpan ⟨7735,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7735,by decide⟩ = (⟨11729639,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7735,by decide⟩ = (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7735_0_0j0
  · exact n7735_0_0j1
  · exact n7735_0_0j2
  · exact n7735_0_0j3
  · exact n7735_0_0j4
  · exact n7735_0_0j5
  · exact n7735_0_0j6
  · exact n7735_0_0j7
  · exact n7735_0_0j8
  · exact n7735_0_0j9
  · exact n7735_0_0j10
private theorem n7736_0_0j0 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t0
private theorem n7736_0_0j1 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t1
private theorem n7736_0_0j2 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t2
private theorem n7736_0_0j3 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t3
private theorem n7736_0_0j5 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t5
private theorem n7736_0_0j6 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7736_0_0v (fun _ => activeSpan132) n7736_0_0t6
private theorem n7736_0_0j7 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t7
private theorem n7736_0_0j8 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t8
private theorem n7736_0_0j9 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7736_0_0v (by simp) n7736_0_0t9
private theorem n7736_0_0j4 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7736_valid endpointValue7737_valid endpointPass7736_4
private theorem n7736_0_0j10 : SpanFeatureComponent (atomOwner ⟨7736,by decide⟩) 132 (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) (⟨139021993,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7736_valid endpointValue7737_valid endpointPass7736_10
theorem atomReplay7736 : Numerics.SpanFeatureBounds (atomOwner ⟨7736,by decide⟩) (atomSpan ⟨7736,by decide⟩) (atomLeft ⟨7736,by decide⟩) (atomRight ⟨7736,by decide⟩) := by
  have hs : atomSpan ⟨7736,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7736,by decide⟩ = (⟨30028313287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7736,by decide⟩ = (⟨139021993,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7736_0_0j0
  · exact n7736_0_0j1
  · exact n7736_0_0j2
  · exact n7736_0_0j3
  · exact n7736_0_0j4
  · exact n7736_0_0j5
  · exact n7736_0_0j6
  · exact n7736_0_0j7
  · exact n7736_0_0j8
  · exact n7736_0_0j9
  · exact n7736_0_0j10
private theorem n7737_0_0j0 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t0
private theorem n7737_0_0j1 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t1
private theorem n7737_0_0j2 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t2
private theorem n7737_0_0j3 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t3
private theorem n7737_0_0j5 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t5
private theorem n7737_0_0j6 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7737_0_0v (fun _ => activeSpan132) n7737_0_0t6
private theorem n7737_0_0j7 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t7
private theorem n7737_0_0j8 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t8
private theorem n7737_0_0j9 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7737_0_0v (by simp) n7737_0_0t9
private theorem n7737_0_0j4 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7737_valid endpointValue7738_valid endpointPass7737_4
private theorem n7737_0_0j10 : SpanFeatureComponent (atomOwner ⟨7737,by decide⟩) 132 (⟨139021993,209715200,by decide,by decide⟩ : ℚ) (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7737_valid endpointValue7738_valid endpointPass7737_10
theorem atomReplay7737 : Numerics.SpanFeatureBounds (atomOwner ⟨7737,by decide⟩) (atomSpan ⟨7737,by decide⟩) (atomLeft ⟨7737,by decide⟩) (atomRight ⟨7737,by decide⟩) := by
  have hs : atomSpan ⟨7737,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7737,by decide⟩ = (⟨139021993,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7737,by decide⟩ = (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7737_0_0j0
  · exact n7737_0_0j1
  · exact n7737_0_0j2
  · exact n7737_0_0j3
  · exact n7737_0_0j4
  · exact n7737_0_0j5
  · exact n7737_0_0j6
  · exact n7737_0_0j7
  · exact n7737_0_0j8
  · exact n7737_0_0j9
  · exact n7737_0_0j10
private theorem n7738_0_0j0 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t0
private theorem n7738_0_0j1 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t1
private theorem n7738_0_0j2 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t2
private theorem n7738_0_0j3 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t3
private theorem n7738_0_0j5 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t5
private theorem n7738_0_0j6 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7738_0_0v (fun _ => activeSpan132) n7738_0_0t6
private theorem n7738_0_0j7 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t7
private theorem n7738_0_0j8 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t8
private theorem n7738_0_0j9 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7738_0_0v (by simp) n7738_0_0t9
private theorem n7738_0_0j4 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7738_valid endpointValue7739_valid endpointPass7738_4
private theorem n7738_0_0j10 : SpanFeatureComponent (atomOwner ⟨7738,by decide⟩) 132 (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) (⟨469212877,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7738_valid endpointValue7739_valid endpointPass7738_10
theorem atomReplay7738 : Numerics.SpanFeatureBounds (atomOwner ⟨7738,by decide⟩) (atomSpan ⟨7738,by decide⟩) (atomLeft ⟨7738,by decide⟩) (atomRight ⟨7738,by decide⟩) := by
  have hs : atomSpan ⟨7738,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7738,by decide⟩ = (⟨30029187437,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7738,by decide⟩ = (⟨469212877,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7738_0_0j0
  · exact n7738_0_0j1
  · exact n7738_0_0j2
  · exact n7738_0_0j3
  · exact n7738_0_0j4
  · exact n7738_0_0j5
  · exact n7738_0_0j6
  · exact n7738_0_0j7
  · exact n7738_0_0j8
  · exact n7738_0_0j9
  · exact n7738_0_0j10
private theorem n7739_0_0j0 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t0
private theorem n7739_0_0j1 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t1
private theorem n7739_0_0j2 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t2
private theorem n7739_0_0j3 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t3
private theorem n7739_0_0j5 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t5
private theorem n7739_0_0j6 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7739_0_0v (fun _ => activeSpan132) n7739_0_0t6
private theorem n7739_0_0j7 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t7
private theorem n7739_0_0j8 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t8
private theorem n7739_0_0j9 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7739_0_0v (by simp) n7739_0_0t9
private theorem n7739_0_0j4 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7739_valid endpointValue7740_valid endpointPass7739_4
private theorem n7739_0_0j10 : SpanFeatureComponent (atomOwner ⟨7739,by decide⟩) 132 (⟨469212877,707788800,by decide,by decide⟩ : ℚ) (⟨222444893,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7739_valid endpointValue7740_valid endpointPass7739_10
theorem atomReplay7739 : Numerics.SpanFeatureBounds (atomOwner ⟨7739,by decide⟩) (atomSpan ⟨7739,by decide⟩) (atomLeft ⟨7739,by decide⟩) (atomRight ⟨7739,by decide⟩) := by
  have hs : atomSpan ⟨7739,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7739,by decide⟩ = (⟨469212877,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7739,by decide⟩ = (⟨222444893,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7739_0_0j0
  · exact n7739_0_0j1
  · exact n7739_0_0j2
  · exact n7739_0_0j3
  · exact n7739_0_0j4
  · exact n7739_0_0j5
  · exact n7739_0_0j6
  · exact n7739_0_0j7
  · exact n7739_0_0j8
  · exact n7739_0_0j9
  · exact n7739_0_0j10
private theorem n7740_0_0j0 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t0
private theorem n7740_0_0j1 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t1
private theorem n7740_0_0j2 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t2
private theorem n7740_0_0j3 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t3
private theorem n7740_0_0j5 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t5
private theorem n7740_0_0j6 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7740_0_0v (fun _ => activeSpan132) n7740_0_0t6
private theorem n7740_0_0j7 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t7
private theorem n7740_0_0j8 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t8
private theorem n7740_0_0j9 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7740_0_0v (by simp) n7740_0_0t9
private theorem n7740_0_0j4 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7740_valid endpointValue7741_valid endpointPass7740_4
private theorem n7740_0_0j10 : SpanFeatureComponent (atomOwner ⟨7740,by decide⟩) 132 (⟨222444893,335544320,by decide,by decide⟩ : ℚ) (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7740_valid endpointValue7741_valid endpointPass7740_10
theorem atomReplay7740 : Numerics.SpanFeatureBounds (atomOwner ⟨7740,by decide⟩) (atomSpan ⟨7740,by decide⟩) (atomLeft ⟨7740,by decide⟩) (atomRight ⟨7740,by decide⟩) := by
  have hs : atomSpan ⟨7740,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7740,by decide⟩ = (⟨222444893,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7740,by decide⟩ = (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7740_0_0j0
  · exact n7740_0_0j1
  · exact n7740_0_0j2
  · exact n7740_0_0j3
  · exact n7740_0_0j4
  · exact n7740_0_0j5
  · exact n7740_0_0j6
  · exact n7740_0_0j7
  · exact n7740_0_0j8
  · exact n7740_0_0j9
  · exact n7740_0_0j10
private theorem n7741_0_0j0 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t0
private theorem n7741_0_0j1 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t1
private theorem n7741_0_0j2 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t2
private theorem n7741_0_0j3 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t3
private theorem n7741_0_0j5 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t5
private theorem n7741_0_0j6 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7741_0_0v (fun _ => activeSpan132) n7741_0_0t6
private theorem n7741_0_0j7 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t7
private theorem n7741_0_0j8 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t8
private theorem n7741_0_0j9 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7741_0_0v (by simp) n7741_0_0t9
private theorem n7741_0_0j4 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7741_valid endpointValue7742_valid endpointPass7741_4
private theorem n7741_0_0j10 : SpanFeatureComponent (atomOwner ⟨7741,by decide⟩) 132 (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7741_valid endpointValue7742_valid endpointPass7741_10
theorem atomReplay7741 : Numerics.SpanFeatureBounds (atomOwner ⟨7741,by decide⟩) (atomSpan ⟨7741,by decide⟩) (atomLeft ⟨7741,by decide⟩) (atomRight ⟨7741,by decide⟩) := by
  have hs : atomSpan ⟨7741,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7741,by decide⟩ = (⟨3753812089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7741,by decide⟩ = (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7741_0_0j0
  · exact n7741_0_0j1
  · exact n7741_0_0j2
  · exact n7741_0_0j3
  · exact n7741_0_0j4
  · exact n7741_0_0j5
  · exact n7741_0_0j6
  · exact n7741_0_0j7
  · exact n7741_0_0j8
  · exact n7741_0_0j9
  · exact n7741_0_0j10
private theorem n7742_0_0j0 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t0
private theorem n7742_0_0j1 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t1
private theorem n7742_0_0j2 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t2
private theorem n7742_0_0j3 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t3
private theorem n7742_0_0j5 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t5
private theorem n7742_0_0j6 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7742_0_0v (fun _ => activeSpan132) n7742_0_0t6
private theorem n7742_0_0j7 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t7
private theorem n7742_0_0j8 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t8
private theorem n7742_0_0j9 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7742_0_0v (by simp) n7742_0_0t9
private theorem n7742_0_0j4 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7742_valid endpointValue7743_valid endpointPass7742_4
private theorem n7742_0_0j10 : SpanFeatureComponent (atomOwner ⟨7742,by decide⟩) 132 (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) (⟨271551,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7742_valid endpointValue7743_valid endpointPass7742_10
theorem atomReplay7742 : Numerics.SpanFeatureBounds (atomOwner ⟨7742,by decide⟩) (atomSpan ⟨7742,by decide⟩) (atomLeft ⟨7742,by decide⟩) (atomRight ⟨7742,by decide⟩) := by
  have hs : atomSpan ⟨7742,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7742,by decide⟩ = (⟨30030932593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7742,by decide⟩ = (⟨271551,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7742_0_0j0
  · exact n7742_0_0j1
  · exact n7742_0_0j2
  · exact n7742_0_0j3
  · exact n7742_0_0j4
  · exact n7742_0_0j5
  · exact n7742_0_0j6
  · exact n7742_0_0j7
  · exact n7742_0_0j8
  · exact n7742_0_0j9
  · exact n7742_0_0j10
private theorem n7743_0_0j0 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t0
private theorem n7743_0_0j1 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t1
private theorem n7743_0_0j2 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t2
private theorem n7743_0_0j3 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t3
private theorem n7743_0_0j5 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t5
private theorem n7743_0_0j6 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7743_0_0v (fun _ => activeSpan132) n7743_0_0t6
private theorem n7743_0_0j7 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t7
private theorem n7743_0_0j8 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t8
private theorem n7743_0_0j9 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7743_0_0v (by simp) n7743_0_0t9
private theorem n7743_0_0j4 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7743_valid endpointValue7744_valid endpointPass7743_4
private theorem n7743_0_0j10 : SpanFeatureComponent (atomOwner ⟨7743,by decide⟩) 132 (⟨271551,409600,by decide,by decide⟩ : ℚ) (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7743_valid endpointValue7744_valid endpointPass7743_10
theorem atomReplay7743 : Numerics.SpanFeatureBounds (atomOwner ⟨7743,by decide⟩) (atomSpan ⟨7743,by decide⟩) (atomLeft ⟨7743,by decide⟩) (atomRight ⟨7743,by decide⟩) := by
  have hs : atomSpan ⟨7743,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7743,by decide⟩ = (⟨271551,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7743,by decide⟩ = (⟨30031803503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7743_0_0j0
  · exact n7743_0_0j1
  · exact n7743_0_0j2
  · exact n7743_0_0j3
  · exact n7743_0_0j4
  · exact n7743_0_0j5
  · exact n7743_0_0j6
  · exact n7743_0_0j7
  · exact n7743_0_0j8
  · exact n7743_0_0j9
  · exact n7743_0_0j10

theorem replayPart241 : CoversIndices AtomReplayed 7712 7744 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7712 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7712
  · intro h
    exact atomReplay7713
  · intro h
    exact atomReplay7714
  · intro h
    exact atomReplay7715
  · intro h
    exact atomReplay7716
  · intro h
    exact atomReplay7717
  · intro h
    exact atomReplay7718
  · intro h
    exact atomReplay7719
  · intro h
    exact atomReplay7720
  · intro h
    exact atomReplay7721
  · intro h
    exact atomReplay7722
  · intro h
    exact atomReplay7723
  · intro h
    exact atomReplay7724
  · intro h
    exact atomReplay7725
  · intro h
    exact atomReplay7726
  · intro h
    exact atomReplay7727
  · intro h
    exact atomReplay7728
  · intro h
    exact atomReplay7729
  · intro h
    exact atomReplay7730
  · intro h
    exact atomReplay7731
  · intro h
    exact atomReplay7732
  · intro h
    exact atomReplay7733
  · intro h
    exact atomReplay7734
  · intro h
    exact atomReplay7735
  · intro h
    exact atomReplay7736
  · intro h
    exact atomReplay7737
  · intro h
    exact atomReplay7738
  · intro h
    exact atomReplay7739
  · intro h
    exact atomReplay7740
  · intro h
    exact atomReplay7741
  · intro h
    exact atomReplay7742
  · intro h
    exact atomReplay7743
end Frankl.CertificateFeature
