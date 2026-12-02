import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part341
import Frankl.CertificateFeatureReplay.Part339
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10912_0_0j0 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t0
private theorem n10912_0_0j1 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t1
private theorem n10912_0_0j2 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t2
private theorem n10912_0_0j3 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t3
private theorem n10912_0_0j5 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t5
private theorem n10912_0_0j6 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10912_0_0v (fun _ => activeSpan138) n10912_0_0t6
private theorem n10912_0_0j7 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t7
private theorem n10912_0_0j8 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t8
private theorem n10912_0_0j9 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10912_0_0v (by simp) n10912_0_0t9
private theorem n10912_0_0j4 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10912_valid endpointValue10913_valid endpointPass10912_4
private theorem n10912_0_0j10 : SpanFeatureComponent (atomOwner ⟨10912,by decide⟩) 138 (⟨488827277,707788800,by decide,by decide⟩ : ℚ) (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10912_valid endpointValue10913_valid endpointPass10912_10
theorem atomReplay10912 : Numerics.SpanFeatureBounds (atomOwner ⟨10912,by decide⟩) (atomSpan ⟨10912,by decide⟩) (atomLeft ⟨10912,by decide⟩) (atomRight ⟨10912,by decide⟩) := by
  have hs : atomSpan ⟨10912,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10912,by decide⟩ = (⟨488827277,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10912,by decide⟩ = (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10912_0_0j0
  · exact n10912_0_0j1
  · exact n10912_0_0j2
  · exact n10912_0_0j3
  · exact n10912_0_0j4
  · exact n10912_0_0j5
  · exact n10912_0_0j6
  · exact n10912_0_0j7
  · exact n10912_0_0j8
  · exact n10912_0_0j9
  · exact n10912_0_0j10
private theorem n10913_0_0j0 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t0
private theorem n10913_0_0j1 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t1
private theorem n10913_0_0j2 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t2
private theorem n10913_0_0j3 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t3
private theorem n10913_0_0j5 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t5
private theorem n10913_0_0j6 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10913_0_0v (fun _ => activeSpan138) n10913_0_0t6
private theorem n10913_0_0j7 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t7
private theorem n10913_0_0j8 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t8
private theorem n10913_0_0j9 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10913_0_0v (by simp) n10913_0_0t9
private theorem n10913_0_0j4 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10913_valid endpointValue10914_valid endpointPass10913_4
private theorem n10913_0_0j10 : SpanFeatureComponent (atomOwner ⟨10913,by decide⟩) 138 (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) (⟨144840571,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10913_valid endpointValue10914_valid endpointPass10913_10
theorem atomReplay10913 : Numerics.SpanFeatureBounds (atomOwner ⟨10913,by decide⟩) (atomSpan ⟨10913,by decide⟩) (atomLeft ⟨10913,by decide⟩) (atomRight ⟨10913,by decide⟩) := by
  have hs : atomSpan ⟨10913,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10913,by decide⟩ = (⟨31285253899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10913,by decide⟩ = (⟨144840571,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10913_0_0j0
  · exact n10913_0_0j1
  · exact n10913_0_0j2
  · exact n10913_0_0j3
  · exact n10913_0_0j4
  · exact n10913_0_0j5
  · exact n10913_0_0j6
  · exact n10913_0_0j7
  · exact n10913_0_0j8
  · exact n10913_0_0j9
  · exact n10913_0_0j10
private theorem n10914_0_0j0 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t0
private theorem n10914_0_0j1 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t1
private theorem n10914_0_0j2 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t2
private theorem n10914_0_0j3 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t3
private theorem n10914_0_0j5 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t5
private theorem n10914_0_0j6 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10914_0_0v (fun _ => activeSpan138) n10914_0_0t6
private theorem n10914_0_0j7 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t7
private theorem n10914_0_0j8 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t8
private theorem n10914_0_0j9 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10914_0_0v (by simp) n10914_0_0t9
private theorem n10914_0_0j4 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10914_valid endpointValue10915_valid endpointPass10914_4
private theorem n10914_0_0j10 : SpanFeatureComponent (atomOwner ⟨10914,by decide⟩) 138 (⟨144840571,209715200,by decide,by decide⟩ : ℚ) (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10914_valid endpointValue10915_valid endpointPass10914_10
theorem atomReplay10914 : Numerics.SpanFeatureBounds (atomOwner ⟨10914,by decide⟩) (atomSpan ⟨10914,by decide⟩) (atomLeft ⟨10914,by decide⟩) (atomRight ⟨10914,by decide⟩) := by
  have hs : atomSpan ⟨10914,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10914,by decide⟩ = (⟨144840571,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10914,by decide⟩ = (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10914_0_0j0
  · exact n10914_0_0j1
  · exact n10914_0_0j2
  · exact n10914_0_0j3
  · exact n10914_0_0j4
  · exact n10914_0_0j5
  · exact n10914_0_0j6
  · exact n10914_0_0j7
  · exact n10914_0_0j8
  · exact n10914_0_0j9
  · exact n10914_0_0j10
private theorem n10915_0_0j0 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t0
private theorem n10915_0_0j1 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t1
private theorem n10915_0_0j2 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t2
private theorem n10915_0_0j3 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t3
private theorem n10915_0_0j5 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t5
private theorem n10915_0_0j6 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10915_0_0v (fun _ => activeSpan138) n10915_0_0t6
private theorem n10915_0_0j7 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t7
private theorem n10915_0_0j8 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t8
private theorem n10915_0_0j9 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10915_0_0v (by simp) n10915_0_0t9
private theorem n10915_0_0j4 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10915_valid endpointValue10916_valid endpointPass10915_4
private theorem n10915_0_0j10 : SpanFeatureComponent (atomOwner ⟨10915,by decide⟩) 138 (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) (⟨7638229,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10915_valid endpointValue10916_valid endpointPass10915_10
theorem atomReplay10915 : Numerics.SpanFeatureBounds (atomOwner ⟨10915,by decide⟩) (atomSpan ⟨10915,by decide⟩) (atomLeft ⟨10915,by decide⟩) (atomRight ⟨10915,by decide⟩) := by
  have hs : atomSpan ⟨10915,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10915,by decide⟩ = (⟨31285874033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10915,by decide⟩ = (⟨7638229,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10915_0_0j0
  · exact n10915_0_0j1
  · exact n10915_0_0j2
  · exact n10915_0_0j3
  · exact n10915_0_0j4
  · exact n10915_0_0j5
  · exact n10915_0_0j6
  · exact n10915_0_0j7
  · exact n10915_0_0j8
  · exact n10915_0_0j9
  · exact n10915_0_0j10
private theorem n10916_0_0j0 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t0
private theorem n10916_0_0j1 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t1
private theorem n10916_0_0j2 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t2
private theorem n10916_0_0j3 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t3
private theorem n10916_0_0j5 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t5
private theorem n10916_0_0j6 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10916_0_0v (fun _ => activeSpan138) n10916_0_0t6
private theorem n10916_0_0j7 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t7
private theorem n10916_0_0j8 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t8
private theorem n10916_0_0j9 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10916_0_0v (by simp) n10916_0_0t9
private theorem n10916_0_0j4 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10916_valid endpointValue10917_valid endpointPass10916_4
private theorem n10916_0_0j10 : SpanFeatureComponent (atomOwner ⟨10916,by decide⟩) 138 (⟨7638229,11059200,by decide,by decide⟩ : ℚ) (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10916_valid endpointValue10917_valid endpointPass10916_10
theorem atomReplay10916 : Numerics.SpanFeatureBounds (atomOwner ⟨10916,by decide⟩) (atomSpan ⟨10916,by decide⟩) (atomLeft ⟨10916,by decide⟩) (atomRight ⟨10916,by decide⟩) := by
  have hs : atomSpan ⟨10916,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10916,by decide⟩ = (⟨7638229,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10916,by decide⟩ = (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10916_0_0j0
  · exact n10916_0_0j1
  · exact n10916_0_0j2
  · exact n10916_0_0j3
  · exact n10916_0_0j4
  · exact n10916_0_0j5
  · exact n10916_0_0j6
  · exact n10916_0_0j7
  · exact n10916_0_0j8
  · exact n10916_0_0j9
  · exact n10916_0_0j10
private theorem n10917_0_0j0 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t0
private theorem n10917_0_0j1 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t1
private theorem n10917_0_0j2 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t2
private theorem n10917_0_0j3 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t3
private theorem n10917_0_0j5 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t5
private theorem n10917_0_0j6 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10917_0_0v (fun _ => activeSpan138) n10917_0_0t6
private theorem n10917_0_0j7 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t7
private theorem n10917_0_0j8 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t8
private theorem n10917_0_0j9 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10917_0_0v (by simp) n10917_0_0t9
private theorem n10917_0_0j4 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10917_valid endpointValue10918_valid endpointPass10917_4
private theorem n10917_0_0j10 : SpanFeatureComponent (atomOwner ⟨10917,by decide⟩) 138 (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10917_valid endpointValue10918_valid endpointPass10917_10
theorem atomReplay10917 : Numerics.SpanFeatureBounds (atomOwner ⟨10917,by decide⟩) (atomSpan ⟨10917,by decide⟩) (atomLeft ⟨10917,by decide⟩) (atomRight ⟨10917,by decide⟩) := by
  have hs : atomSpan ⟨10917,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10917,by decide⟩ = (⟨1158759229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10917,by decide⟩ = (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10917_0_0j0
  · exact n10917_0_0j1
  · exact n10917_0_0j2
  · exact n10917_0_0j3
  · exact n10917_0_0j4
  · exact n10917_0_0j5
  · exact n10917_0_0j6
  · exact n10917_0_0j7
  · exact n10917_0_0j8
  · exact n10917_0_0j9
  · exact n10917_0_0j10
private theorem n10918_0_0j0 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t0
private theorem n10918_0_0j1 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t1
private theorem n10918_0_0j2 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t2
private theorem n10918_0_0j3 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t3
private theorem n10918_0_0j5 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t5
private theorem n10918_0_0j6 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10918_0_0v (fun _ => activeSpan138) n10918_0_0t6
private theorem n10918_0_0j7 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t7
private theorem n10918_0_0j8 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t8
private theorem n10918_0_0j9 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10918_0_0v (by simp) n10918_0_0t9
private theorem n10918_0_0j4 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10918_valid endpointValue10919_valid endpointPass10918_4
private theorem n10918_0_0j10 : SpanFeatureComponent (atomOwner ⟨10918,by decide⟩) 138 (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10918_valid endpointValue10919_valid endpointPass10918_10
theorem atomReplay10918 : Numerics.SpanFeatureBounds (atomOwner ⟨10918,by decide⟩) (atomSpan ⟨10918,by decide⟩) (atomLeft ⟨10918,by decide⟩) (atomRight ⟨10918,by decide⟩) := by
  have hs : atomSpan ⟨10918,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10918,by decide⟩ = (⟨3910851703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10918,by decide⟩ = (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10918_0_0j0
  · exact n10918_0_0j1
  · exact n10918_0_0j2
  · exact n10918_0_0j3
  · exact n10918_0_0j4
  · exact n10918_0_0j5
  · exact n10918_0_0j6
  · exact n10918_0_0j7
  · exact n10918_0_0j8
  · exact n10918_0_0j9
  · exact n10918_0_0j10
private theorem n10919_0_0j0 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t0
private theorem n10919_0_0j1 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t1
private theorem n10919_0_0j2 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t2
private theorem n10919_0_0j3 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t3
private theorem n10919_0_0j5 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t5
private theorem n10919_0_0j6 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10919_0_0v (fun _ => activeSpan138) n10919_0_0t6
private theorem n10919_0_0j7 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t7
private theorem n10919_0_0j8 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t8
private theorem n10919_0_0j9 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10919_0_0v (by simp) n10919_0_0t9
private theorem n10919_0_0j4 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10919_valid endpointValue10920_valid endpointPass10919_4
private theorem n10919_0_0j10 : SpanFeatureComponent (atomOwner ⟨10919,by decide⟩) 138 (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) (⟨18106161,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10919_valid endpointValue10920_valid endpointPass10919_10
theorem atomReplay10919 : Numerics.SpanFeatureBounds (atomOwner ⟨10919,by decide⟩) (atomSpan ⟨10919,by decide⟩) (atomLeft ⟨10919,by decide⟩) (atomRight ⟨10919,by decide⟩) := by
  have hs : atomSpan ⟨10919,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10919,by decide⟩ = (⟨31287129301,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10919,by decide⟩ = (⟨18106161,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10919_0_0j0
  · exact n10919_0_0j1
  · exact n10919_0_0j2
  · exact n10919_0_0j3
  · exact n10919_0_0j4
  · exact n10919_0_0j5
  · exact n10919_0_0j6
  · exact n10919_0_0j7
  · exact n10919_0_0j8
  · exact n10919_0_0j9
  · exact n10919_0_0j10
private theorem n10920_0_0j0 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t0
private theorem n10920_0_0j1 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t1
private theorem n10920_0_0j2 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t2
private theorem n10920_0_0j3 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t3
private theorem n10920_0_0j5 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t5
private theorem n10920_0_0j6 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10920_0_0v (fun _ => activeSpan138) n10920_0_0t6
private theorem n10920_0_0j7 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t7
private theorem n10920_0_0j8 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t8
private theorem n10920_0_0j9 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10920_0_0v (by simp) n10920_0_0t9
private theorem n10920_0_0j4 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10920_valid endpointValue10921_valid endpointPass10920_4
private theorem n10920_0_0j10 : SpanFeatureComponent (atomOwner ⟨10920,by decide⟩) 138 (⟨18106161,26214400,by decide,by decide⟩ : ℚ) (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10920_valid endpointValue10921_valid endpointPass10920_10
theorem atomReplay10920 : Numerics.SpanFeatureBounds (atomOwner ⟨10920,by decide⟩) (atomSpan ⟨10920,by decide⟩) (atomLeft ⟨10920,by decide⟩) (atomRight ⟨10920,by decide⟩) := by
  have hs : atomSpan ⟨10920,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10920,by decide⟩ = (⟨18106161,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10920,by decide⟩ = (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10920_0_0j0
  · exact n10920_0_0j1
  · exact n10920_0_0j2
  · exact n10920_0_0j3
  · exact n10920_0_0j4
  · exact n10920_0_0j5
  · exact n10920_0_0j6
  · exact n10920_0_0j7
  · exact n10920_0_0j8
  · exact n10920_0_0j9
  · exact n10920_0_0j10
private theorem n10921_0_0j0 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t0
private theorem n10921_0_0j1 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t1
private theorem n10921_0_0j2 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t2
private theorem n10921_0_0j3 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t3
private theorem n10921_0_0j5 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t5
private theorem n10921_0_0j6 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10921_0_0v (fun _ => activeSpan138) n10921_0_0t6
private theorem n10921_0_0j7 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t7
private theorem n10921_0_0j8 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t8
private theorem n10921_0_0j9 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10921_0_0v (by simp) n10921_0_0t9
private theorem n10921_0_0j4 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10921_valid endpointValue10922_valid endpointPass10921_4
private theorem n10921_0_0j10 : SpanFeatureComponent (atomOwner ⟨10921,by decide⟩) 138 (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10921_valid endpointValue10922_valid endpointPass10921_10
theorem atomReplay10921 : Numerics.SpanFeatureBounds (atomOwner ⟨10921,by decide⟩) (atomSpan ⟨10921,by decide⟩) (atomLeft ⟨10921,by decide⟩) (atomRight ⟨10921,by decide⟩) := by
  have hs : atomSpan ⟨10921,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10921,by decide⟩ = (⟨31287764339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10921,by decide⟩ = (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10921_0_0j0
  · exact n10921_0_0j1
  · exact n10921_0_0j2
  · exact n10921_0_0j3
  · exact n10921_0_0j4
  · exact n10921_0_0j5
  · exact n10921_0_0j6
  · exact n10921_0_0j7
  · exact n10921_0_0j8
  · exact n10921_0_0j9
  · exact n10921_0_0j10
private theorem n10922_0_0j0 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t0
private theorem n10922_0_0j1 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t1
private theorem n10922_0_0j2 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t2
private theorem n10922_0_0j3 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t3
private theorem n10922_0_0j5 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t5
private theorem n10922_0_0j6 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10922_0_0v (fun _ => activeSpan138) n10922_0_0t6
private theorem n10922_0_0j7 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t7
private theorem n10922_0_0j8 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t8
private theorem n10922_0_0j9 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10922_0_0v (by simp) n10922_0_0t9
private theorem n10922_0_0j4 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10922_valid endpointValue10923_valid endpointPass10922_4
private theorem n10922_0_0j10 : SpanFeatureComponent (atomOwner ⟨10922,by decide⟩) 138 (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10922_valid endpointValue10923_valid endpointPass10922_10
theorem atomReplay10922 : Numerics.SpanFeatureBounds (atomOwner ⟨10922,by decide⟩) (atomSpan ⟨10922,by decide⟩) (atomLeft ⟨10922,by decide⟩) (atomRight ⟨10922,by decide⟩) := by
  have hs : atomSpan ⟨10922,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10922,by decide⟩ = (⟨3911010461,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10922,by decide⟩ = (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10922_0_0j0
  · exact n10922_0_0j1
  · exact n10922_0_0j2
  · exact n10922_0_0j3
  · exact n10922_0_0j4
  · exact n10922_0_0j5
  · exact n10922_0_0j6
  · exact n10922_0_0j7
  · exact n10922_0_0j8
  · exact n10922_0_0j9
  · exact n10922_0_0j10
private theorem n10923_0_0j0 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t0
private theorem n10923_0_0j1 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t1
private theorem n10923_0_0j2 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t2
private theorem n10923_0_0j3 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t3
private theorem n10923_0_0j5 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t5
private theorem n10923_0_0j6 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10923_0_0v (fun _ => activeSpan138) n10923_0_0t6
private theorem n10923_0_0j7 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t7
private theorem n10923_0_0j8 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t8
private theorem n10923_0_0j9 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10923_0_0v (by simp) n10923_0_0t9
private theorem n10923_0_0j4 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10923_valid endpointValue10924_valid endpointPass10923_4
private theorem n10923_0_0j10 : SpanFeatureComponent (atomOwner ⟨10923,by decide⟩) 138 (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) (⟨61110793,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10923_valid endpointValue10924_valid endpointPass10923_10
theorem atomReplay10923 : Numerics.SpanFeatureBounds (atomOwner ⟨10923,by decide⟩) (atomSpan ⟨10923,by decide⟩) (atomLeft ⟨10923,by decide⟩) (atomRight ⟨10923,by decide⟩) := by
  have hs : atomSpan ⟨10923,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10923,by decide⟩ = (⟨1158829787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10923,by decide⟩ = (⟨61110793,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10923_0_0j0
  · exact n10923_0_0j1
  · exact n10923_0_0j2
  · exact n10923_0_0j3
  · exact n10923_0_0j4
  · exact n10923_0_0j5
  · exact n10923_0_0j6
  · exact n10923_0_0j7
  · exact n10923_0_0j8
  · exact n10923_0_0j9
  · exact n10923_0_0j10
private theorem n10924_0_0j0 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t0
private theorem n10924_0_0j1 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t1
private theorem n10924_0_0j2 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t2
private theorem n10924_0_0j3 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t3
private theorem n10924_0_0j5 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t5
private theorem n10924_0_0j6 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10924_0_0v (fun _ => activeSpan138) n10924_0_0t6
private theorem n10924_0_0j7 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t7
private theorem n10924_0_0j8 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t8
private theorem n10924_0_0j9 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10924_0_0v (by simp) n10924_0_0t9
private theorem n10924_0_0j4 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10924_valid endpointValue10925_valid endpointPass10924_4
private theorem n10924_0_0j10 : SpanFeatureComponent (atomOwner ⟨10924,by decide⟩) 138 (⟨61110793,88473600,by decide,by decide⟩ : ℚ) (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10924_valid endpointValue10925_valid endpointPass10924_10
theorem atomReplay10924 : Numerics.SpanFeatureBounds (atomOwner ⟨10924,by decide⟩) (atomSpan ⟨10924,by decide⟩) (atomLeft ⟨10924,by decide⟩) (atomRight ⟨10924,by decide⟩) := by
  have hs : atomSpan ⟨10924,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10924,by decide⟩ = (⟨61110793,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10924,by decide⟩ = (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10924_0_0j0
  · exact n10924_0_0j1
  · exact n10924_0_0j2
  · exact n10924_0_0j3
  · exact n10924_0_0j4
  · exact n10924_0_0j5
  · exact n10924_0_0j6
  · exact n10924_0_0j7
  · exact n10924_0_0j8
  · exact n10924_0_0j9
  · exact n10924_0_0j10
private theorem n10925_0_0j0 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t0
private theorem n10925_0_0j1 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t1
private theorem n10925_0_0j2 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t2
private theorem n10925_0_0j3 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t3
private theorem n10925_0_0j5 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t5
private theorem n10925_0_0j6 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10925_0_0v (fun _ => activeSpan138) n10925_0_0t6
private theorem n10925_0_0j7 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t7
private theorem n10925_0_0j8 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t8
private theorem n10925_0_0j9 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10925_0_0v (by simp) n10925_0_0t9
private theorem n10925_0_0j4 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10925_valid endpointValue10926_valid endpointPass10925_4
private theorem n10925_0_0j10 : SpanFeatureComponent (atomOwner ⟨10925,by decide⟩) 138 (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) (⟨144858209,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10925_valid endpointValue10926_valid endpointPass10925_10
theorem atomReplay10925 : Numerics.SpanFeatureBounds (atomOwner ⟨10925,by decide⟩) (atomSpan ⟨10925,by decide⟩) (atomLeft ⟨10925,by decide⟩) (atomRight ⟨10925,by decide⟩) := by
  have hs : atomSpan ⟨10925,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10925,by decide⟩ = (⟨31289048983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10925,by decide⟩ = (⟨144858209,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10925_0_0j0
  · exact n10925_0_0j1
  · exact n10925_0_0j2
  · exact n10925_0_0j3
  · exact n10925_0_0j4
  · exact n10925_0_0j5
  · exact n10925_0_0j6
  · exact n10925_0_0j7
  · exact n10925_0_0j8
  · exact n10925_0_0j9
  · exact n10925_0_0j10
private theorem n10926_0_0j0 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t0
private theorem n10926_0_0j1 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t1
private theorem n10926_0_0j2 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t2
private theorem n10926_0_0j3 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t3
private theorem n10926_0_0j5 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t5
private theorem n10926_0_0j6 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10926_0_0v (fun _ => activeSpan138) n10926_0_0t6
private theorem n10926_0_0j7 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t7
private theorem n10926_0_0j8 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t8
private theorem n10926_0_0j9 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10926_0_0v (by simp) n10926_0_0t9
private theorem n10926_0_0j4 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10926_valid endpointValue10927_valid endpointPass10926_4
private theorem n10926_0_0j10 : SpanFeatureComponent (atomOwner ⟨10926,by decide⟩) 138 (⟨144858209,209715200,by decide,by decide⟩ : ℚ) (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10926_valid endpointValue10927_valid endpointPass10926_10
theorem atomReplay10926 : Numerics.SpanFeatureBounds (atomOwner ⟨10926,by decide⟩) (atomSpan ⟨10926,by decide⟩) (atomLeft ⟨10926,by decide⟩) (atomRight ⟨10926,by decide⟩) := by
  have hs : atomSpan ⟨10926,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10926,by decide⟩ = (⟨144858209,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10926,by decide⟩ = (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10926_0_0j0
  · exact n10926_0_0j1
  · exact n10926_0_0j2
  · exact n10926_0_0j3
  · exact n10926_0_0j4
  · exact n10926_0_0j5
  · exact n10926_0_0j6
  · exact n10926_0_0j7
  · exact n10926_0_0j8
  · exact n10926_0_0j9
  · exact n10926_0_0j10
private theorem n10927_0_0j0 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t0
private theorem n10927_0_0j1 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t1
private theorem n10927_0_0j2 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t2
private theorem n10927_0_0j3 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t3
private theorem n10927_0_0j5 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t5
private theorem n10927_0_0j6 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10927_0_0v (fun _ => activeSpan138) n10927_0_0t6
private theorem n10927_0_0j7 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t7
private theorem n10927_0_0j8 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t8
private theorem n10927_0_0j9 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10927_0_0v (by simp) n10927_0_0t9
private theorem n10927_0_0j4 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10927_valid endpointValue10928_valid endpointPass10927_4
private theorem n10927_0_0j10 : SpanFeatureComponent (atomOwner ⟨10927,by decide⟩) 138 (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) (⟨488906641,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10927_valid endpointValue10928_valid endpointPass10927_10
theorem atomReplay10927 : Numerics.SpanFeatureBounds (atomOwner ⟨10927,by decide⟩) (atomSpan ⟨10927,by decide⟩) (atomLeft ⟨10927,by decide⟩) (atomRight ⟨10927,by decide⟩) := by
  have hs : atomSpan ⟨10927,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10927,by decide⟩ = (⟨31289698493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10927,by decide⟩ = (⟨488906641,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10927_0_0j0
  · exact n10927_0_0j1
  · exact n10927_0_0j2
  · exact n10927_0_0j3
  · exact n10927_0_0j4
  · exact n10927_0_0j5
  · exact n10927_0_0j6
  · exact n10927_0_0j7
  · exact n10927_0_0j8
  · exact n10927_0_0j9
  · exact n10927_0_0j10
private theorem n10928_0_0j0 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t0
private theorem n10928_0_0j1 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t1
private theorem n10928_0_0j2 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t2
private theorem n10928_0_0j3 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t3
private theorem n10928_0_0j5 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t5
private theorem n10928_0_0j6 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10928_0_0v (fun _ => activeSpan138) n10928_0_0t6
private theorem n10928_0_0j7 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t7
private theorem n10928_0_0j8 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t8
private theorem n10928_0_0j9 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10928_0_0v (by simp) n10928_0_0t9
private theorem n10928_0_0j4 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10928_valid endpointValue10929_valid endpointPass10928_4
private theorem n10928_0_0j10 : SpanFeatureComponent (atomOwner ⟨10928,by decide⟩) 138 (⟨488906641,707788800,by decide,by decide⟩ : ℚ) (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10928_valid endpointValue10929_valid endpointPass10928_10
theorem atomReplay10928 : Numerics.SpanFeatureBounds (atomOwner ⟨10928,by decide⟩) (atomSpan ⟨10928,by decide⟩) (atomLeft ⟨10928,by decide⟩) (atomRight ⟨10928,by decide⟩) := by
  have hs : atomSpan ⟨10928,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10928,by decide⟩ = (⟨488906641,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10928,by decide⟩ = (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10928_0_0j0
  · exact n10928_0_0j1
  · exact n10928_0_0j2
  · exact n10928_0_0j3
  · exact n10928_0_0j4
  · exact n10928_0_0j5
  · exact n10928_0_0j6
  · exact n10928_0_0j7
  · exact n10928_0_0j8
  · exact n10928_0_0j9
  · exact n10928_0_0j10
private theorem n10929_0_0j0 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t0
private theorem n10929_0_0j1 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t1
private theorem n10929_0_0j2 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t2
private theorem n10929_0_0j3 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t3
private theorem n10929_0_0j5 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t5
private theorem n10929_0_0j6 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10929_0_0v (fun _ => activeSpan138) n10929_0_0t6
private theorem n10929_0_0j7 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t7
private theorem n10929_0_0j8 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t8
private theorem n10929_0_0j9 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10929_0_0v (by simp) n10929_0_0t9
private theorem n10929_0_0j4 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10929_valid endpointValue10930_valid endpointPass10929_4
private theorem n10929_0_0j10 : SpanFeatureComponent (atomOwner ⟨10929,by decide⟩) 138 (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10929_valid endpointValue10930_valid endpointPass10929_10
theorem atomReplay10929 : Numerics.SpanFeatureBounds (atomOwner ⟨10929,by decide⟩) (atomSpan ⟨10929,by decide⟩) (atomLeft ⟨10929,by decide⟩) (atomRight ⟨10929,by decide⟩) := by
  have hs : atomSpan ⟨10929,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10929,by decide⟩ = (⟨1158901953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10929,by decide⟩ = (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10929_0_0j0
  · exact n10929_0_0j1
  · exact n10929_0_0j2
  · exact n10929_0_0j3
  · exact n10929_0_0j4
  · exact n10929_0_0j5
  · exact n10929_0_0j6
  · exact n10929_0_0j7
  · exact n10929_0_0j8
  · exact n10929_0_0j9
  · exact n10929_0_0j10
private theorem n10930_0_0j0 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t0
private theorem n10930_0_0j1 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t1
private theorem n10930_0_0j2 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t2
private theorem n10930_0_0j3 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t3
private theorem n10930_0_0j5 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t5
private theorem n10930_0_0j6 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10930_0_0v (fun _ => activeSpan138) n10930_0_0t6
private theorem n10930_0_0j7 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t7
private theorem n10930_0_0j8 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t8
private theorem n10930_0_0j9 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10930_0_0v (by simp) n10930_0_0t9
private theorem n10930_0_0j4 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10930_valid endpointValue10931_valid endpointPass10930_4
private theorem n10930_0_0j10 : SpanFeatureComponent (atomOwner ⟨10930,by decide⟩) 138 (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10930_valid endpointValue10931_valid endpointPass10930_10
theorem atomReplay10930 : Numerics.SpanFeatureBounds (atomOwner ⟨10930,by decide⟩) (atomSpan ⟨10930,by decide⟩) (atomLeft ⟨10930,by decide⟩) (atomRight ⟨10930,by decide⟩) := by
  have hs : atomSpan ⟨10930,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10930,by decide⟩ = (⟨3911335201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10930,by decide⟩ = (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10930_0_0j0
  · exact n10930_0_0j1
  · exact n10930_0_0j2
  · exact n10930_0_0j3
  · exact n10930_0_0j4
  · exact n10930_0_0j5
  · exact n10930_0_0j6
  · exact n10930_0_0j7
  · exact n10930_0_0j8
  · exact n10930_0_0j9
  · exact n10930_0_0j10
private theorem n10931_0_0j0 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t0
private theorem n10931_0_0j1 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t1
private theorem n10931_0_0j2 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t2
private theorem n10931_0_0j3 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t3
private theorem n10931_0_0j5 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t5
private theorem n10931_0_0j6 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10931_0_0v (fun _ => activeSpan138) n10931_0_0t6
private theorem n10931_0_0j7 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t7
private theorem n10931_0_0j8 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t8
private theorem n10931_0_0j9 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10931_0_0v (by simp) n10931_0_0t9
private theorem n10931_0_0j4 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion146.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10931_valid endpointValue10932_valid endpointPass10931_4
private theorem n10931_0_0j10 : SpanFeatureComponent (atomOwner ⟨10931,by decide⟩) 138 (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) (⟨4421,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion394.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10931_valid endpointValue10932_valid endpointPass10931_10
theorem atomReplay10931 : Numerics.SpanFeatureBounds (atomOwner ⟨10931,by decide⟩) (atomSpan ⟨10931,by decide⟩) (atomLeft ⟨10931,by decide⟩) (atomRight ⟨10931,by decide⟩) := by
  have hs : atomSpan ⟨10931,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10931,by decide⟩ = (⟨31291011649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10931,by decide⟩ = (⟨4421,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10931_0_0j0
  · exact n10931_0_0j1
  · exact n10931_0_0j2
  · exact n10931_0_0j3
  · exact n10931_0_0j4
  · exact n10931_0_0j5
  · exact n10931_0_0j6
  · exact n10931_0_0j7
  · exact n10931_0_0j8
  · exact n10931_0_0j9
  · exact n10931_0_0j10
private theorem n10932_0_0j0 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t0
private theorem n10932_0_0j1 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t1
private theorem n10932_0_0j2 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t2
private theorem n10932_0_0j3 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t3
private theorem n10932_0_0j5 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t5
private theorem n10932_0_0j6 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10932_0_0v (fun _ => activeSpan138) n10932_0_0t6
private theorem n10932_0_0j7 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t7
private theorem n10932_0_0j8 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t8
private theorem n10932_0_0j9 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10932_0_0v (by simp) n10932_0_0t9
private theorem n10932_0_0j4 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10932_valid endpointValue10933_valid endpointPass10932_4
private theorem n10932_0_0j10 : SpanFeatureComponent (atomOwner ⟨10932,by decide⟩) 138 (⟨4421,6400,by decide,by decide⟩ : ℚ) (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10932_valid endpointValue10933_valid endpointPass10932_10
theorem atomReplay10932 : Numerics.SpanFeatureBounds (atomOwner ⟨10932,by decide⟩) (atomSpan ⟨10932,by decide⟩) (atomLeft ⟨10932,by decide⟩) (atomRight ⟨10932,by decide⟩) := by
  have hs : atomSpan ⟨10932,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10932,by decide⟩ = (⟨4421,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10932,by decide⟩ = (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10932_0_0j0
  · exact n10932_0_0j1
  · exact n10932_0_0j2
  · exact n10932_0_0j3
  · exact n10932_0_0j4
  · exact n10932_0_0j5
  · exact n10932_0_0j6
  · exact n10932_0_0j7
  · exact n10932_0_0j8
  · exact n10932_0_0j9
  · exact n10932_0_0j10
private theorem n10933_0_0j0 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t0
private theorem n10933_0_0j1 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t1
private theorem n10933_0_0j2 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t2
private theorem n10933_0_0j3 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t3
private theorem n10933_0_0j5 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t5
private theorem n10933_0_0j6 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10933_0_0v (fun _ => activeSpan138) n10933_0_0t6
private theorem n10933_0_0j7 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t7
private theorem n10933_0_0j8 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t8
private theorem n10933_0_0j9 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10933_0_0v (by simp) n10933_0_0t9
private theorem n10933_0_0j4 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10933_valid endpointValue10934_valid endpointPass10933_4
private theorem n10933_0_0j10 : SpanFeatureComponent (atomOwner ⟨10933,by decide⟩) 138 (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10933_valid endpointValue10934_valid endpointPass10933_10
theorem atomReplay10933 : Numerics.SpanFeatureBounds (atomOwner ⟨10933,by decide⟩) (atomSpan ⟨10933,by decide⟩) (atomLeft ⟨10933,by decide⟩) (atomRight ⟨10933,by decide⟩) := by
  have hs : atomSpan ⟨10933,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10933,by decide⟩ = (⟨31291675199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10933,by decide⟩ = (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10933_0_0j0
  · exact n10933_0_0j1
  · exact n10933_0_0j2
  · exact n10933_0_0j3
  · exact n10933_0_0j4
  · exact n10933_0_0j5
  · exact n10933_0_0j6
  · exact n10933_0_0j7
  · exact n10933_0_0j8
  · exact n10933_0_0j9
  · exact n10933_0_0j10
private theorem n10934_0_0j0 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t0
private theorem n10934_0_0j1 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t1
private theorem n10934_0_0j2 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t2
private theorem n10934_0_0j3 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t3
private theorem n10934_0_0j5 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t5
private theorem n10934_0_0j6 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10934_0_0v (fun _ => activeSpan138) n10934_0_0t6
private theorem n10934_0_0j7 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t7
private theorem n10934_0_0j8 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t8
private theorem n10934_0_0j9 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10934_0_0v (by simp) n10934_0_0t9
private theorem n10934_0_0j4 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10934_valid endpointValue10935_valid endpointPass10934_4
private theorem n10934_0_0j10 : SpanFeatureComponent (atomOwner ⟨10934,by decide⟩) 138 (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10934_valid endpointValue10935_valid endpointPass10934_10
theorem atomReplay10934 : Numerics.SpanFeatureBounds (atomOwner ⟨10934,by decide⟩) (atomSpan ⟨10934,by decide⟩) (atomLeft ⟨10934,by decide⟩) (atomRight ⟨10934,by decide⟩) := by
  have hs : atomSpan ⟨10934,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10934,by decide⟩ = (⟨3911501087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10934,by decide⟩ = (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10934_0_0j0
  · exact n10934_0_0j1
  · exact n10934_0_0j2
  · exact n10934_0_0j3
  · exact n10934_0_0j4
  · exact n10934_0_0j5
  · exact n10934_0_0j6
  · exact n10934_0_0j7
  · exact n10934_0_0j8
  · exact n10934_0_0j9
  · exact n10934_0_0j10
private theorem n10935_0_0j0 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t0
private theorem n10935_0_0j1 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t1
private theorem n10935_0_0j2 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t2
private theorem n10935_0_0j3 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t3
private theorem n10935_0_0j5 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t5
private theorem n10935_0_0j6 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10935_0_0v (fun _ => activeSpan138) n10935_0_0t6
private theorem n10935_0_0j7 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t7
private theorem n10935_0_0j8 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t8
private theorem n10935_0_0j9 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10935_0_0v (by simp) n10935_0_0t9
private theorem n10935_0_0j4 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10935_valid endpointValue10936_valid endpointPass10935_4
private theorem n10935_0_0j10 : SpanFeatureComponent (atomOwner ⟨10935,by decide⟩) 138 (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) (⟨488948111,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10935_valid endpointValue10936_valid endpointPass10935_10
theorem atomReplay10935 : Numerics.SpanFeatureBounds (atomOwner ⟨10935,by decide⟩) (atomSpan ⟨10935,by decide⟩) (atomLeft ⟨10935,by decide⟩) (atomRight ⟨10935,by decide⟩) := by
  have hs : atomSpan ⟨10935,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10935,by decide⟩ = (⟨1158975679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10935,by decide⟩ = (⟨488948111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10935_0_0j0
  · exact n10935_0_0j1
  · exact n10935_0_0j2
  · exact n10935_0_0j3
  · exact n10935_0_0j4
  · exact n10935_0_0j5
  · exact n10935_0_0j6
  · exact n10935_0_0j7
  · exact n10935_0_0j8
  · exact n10935_0_0j9
  · exact n10935_0_0j10
private theorem n10936_0_0j0 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t0
private theorem n10936_0_0j1 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t1
private theorem n10936_0_0j2 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t2
private theorem n10936_0_0j3 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t3
private theorem n10936_0_0j5 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t5
private theorem n10936_0_0j6 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10936_0_0v (fun _ => activeSpan138) n10936_0_0t6
private theorem n10936_0_0j7 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t7
private theorem n10936_0_0j8 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t8
private theorem n10936_0_0j9 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10936_0_0v (by simp) n10936_0_0t9
private theorem n10936_0_0j4 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10936_valid endpointValue10937_valid endpointPass10936_4
private theorem n10936_0_0j10 : SpanFeatureComponent (atomOwner ⟨10936,by decide⟩) 138 (⟨488948111,707788800,by decide,by decide⟩ : ℚ) (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10936_valid endpointValue10937_valid endpointPass10936_10
theorem atomReplay10936 : Numerics.SpanFeatureBounds (atomOwner ⟨10936,by decide⟩) (atomSpan ⟨10936,by decide⟩) (atomLeft ⟨10936,by decide⟩) (atomRight ⟨10936,by decide⟩) := by
  have hs : atomSpan ⟨10936,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10936,by decide⟩ = (⟨488948111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10936,by decide⟩ = (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10936_0_0j0
  · exact n10936_0_0j1
  · exact n10936_0_0j2
  · exact n10936_0_0j3
  · exact n10936_0_0j4
  · exact n10936_0_0j5
  · exact n10936_0_0j6
  · exact n10936_0_0j7
  · exact n10936_0_0j8
  · exact n10936_0_0j9
  · exact n10936_0_0j10
private theorem n10937_0_0j0 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t0
private theorem n10937_0_0j1 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t1
private theorem n10937_0_0j2 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t2
private theorem n10937_0_0j3 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t3
private theorem n10937_0_0j5 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t5
private theorem n10937_0_0j6 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10937_0_0v (fun _ => activeSpan138) n10937_0_0t6
private theorem n10937_0_0j7 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t7
private theorem n10937_0_0j8 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t8
private theorem n10937_0_0j9 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10937_0_0v (by simp) n10937_0_0t9
private theorem n10937_0_0j4 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10937_valid endpointValue10938_valid endpointPass10937_4
private theorem n10937_0_0j10 : SpanFeatureComponent (atomOwner ⟨10937,by decide⟩) 138 (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) (⟨144876639,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10937_valid endpointValue10938_valid endpointPass10937_10
theorem atomReplay10937 : Numerics.SpanFeatureBounds (atomOwner ⟨10937,by decide⟩) (atomSpan ⟨10937,by decide⟩) (atomLeft ⟨10937,by decide⟩) (atomRight ⟨10937,by decide⟩) := by
  have hs : atomSpan ⟨10937,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10937,by decide⟩ = (⟨31293016003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10937,by decide⟩ = (⟨144876639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10937_0_0j0
  · exact n10937_0_0j1
  · exact n10937_0_0j2
  · exact n10937_0_0j3
  · exact n10937_0_0j4
  · exact n10937_0_0j5
  · exact n10937_0_0j6
  · exact n10937_0_0j7
  · exact n10937_0_0j8
  · exact n10937_0_0j9
  · exact n10937_0_0j10
private theorem n10938_0_0j0 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t0
private theorem n10938_0_0j1 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t1
private theorem n10938_0_0j2 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t2
private theorem n10938_0_0j3 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t3
private theorem n10938_0_0j5 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t5
private theorem n10938_0_0j6 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10938_0_0v (fun _ => activeSpan138) n10938_0_0t6
private theorem n10938_0_0j7 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t7
private theorem n10938_0_0j8 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t8
private theorem n10938_0_0j9 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10938_0_0v (by simp) n10938_0_0t9
private theorem n10938_0_0j4 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10938_valid endpointValue10939_valid endpointPass10938_4
private theorem n10938_0_0j10 : SpanFeatureComponent (atomOwner ⟨10938,by decide⟩) 138 (⟨144876639,209715200,by decide,by decide⟩ : ℚ) (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10938_valid endpointValue10939_valid endpointPass10938_10
theorem atomReplay10938 : Numerics.SpanFeatureBounds (atomOwner ⟨10938,by decide⟩) (atomSpan ⟨10938,by decide⟩) (atomLeft ⟨10938,by decide⟩) (atomRight ⟨10938,by decide⟩) := by
  have hs : atomSpan ⟨10938,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10938,by decide⟩ = (⟨144876639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10938,by decide⟩ = (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10938_0_0j0
  · exact n10938_0_0j1
  · exact n10938_0_0j2
  · exact n10938_0_0j3
  · exact n10938_0_0j4
  · exact n10938_0_0j5
  · exact n10938_0_0j6
  · exact n10938_0_0j7
  · exact n10938_0_0j8
  · exact n10938_0_0j9
  · exact n10938_0_0j10
private theorem n10939_0_0j0 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t0
private theorem n10939_0_0j1 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t1
private theorem n10939_0_0j2 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t2
private theorem n10939_0_0j3 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t3
private theorem n10939_0_0j5 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t5
private theorem n10939_0_0j6 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10939_0_0v (fun _ => activeSpan138) n10939_0_0t6
private theorem n10939_0_0j7 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t7
private theorem n10939_0_0j8 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t8
private theorem n10939_0_0j9 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10939_0_0v (by simp) n10939_0_0t9
private theorem n10939_0_0j4 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10939_valid endpointValue10940_valid endpointPass10939_4
private theorem n10939_0_0j10 : SpanFeatureComponent (atomOwner ⟨10939,by decide⟩) 138 (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) (⟨61121159,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10939_valid endpointValue10940_valid endpointPass10939_10
theorem atomReplay10939 : Numerics.SpanFeatureBounds (atomOwner ⟨10939,by decide⟩) (atomSpan ⟨10939,by decide⟩) (atomLeft ⟨10939,by decide⟩) (atomRight ⟨10939,by decide⟩) := by
  have hs : atomSpan ⟨10939,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10939,by decide⟩ = (⟨31293693161,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10939,by decide⟩ = (⟨61121159,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10939_0_0j0
  · exact n10939_0_0j1
  · exact n10939_0_0j2
  · exact n10939_0_0j3
  · exact n10939_0_0j4
  · exact n10939_0_0j5
  · exact n10939_0_0j6
  · exact n10939_0_0j7
  · exact n10939_0_0j8
  · exact n10939_0_0j9
  · exact n10939_0_0j10
private theorem n10940_0_0j0 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t0
private theorem n10940_0_0j1 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t1
private theorem n10940_0_0j2 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t2
private theorem n10940_0_0j3 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t3
private theorem n10940_0_0j5 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t5
private theorem n10940_0_0j6 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10940_0_0v (fun _ => activeSpan138) n10940_0_0t6
private theorem n10940_0_0j7 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t7
private theorem n10940_0_0j8 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t8
private theorem n10940_0_0j9 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10940_0_0v (by simp) n10940_0_0t9
private theorem n10940_0_0j4 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10940_valid endpointValue10941_valid endpointPass10940_4
private theorem n10940_0_0j10 : SpanFeatureComponent (atomOwner ⟨10940,by decide⟩) 138 (⟨61121159,88473600,by decide,by decide⟩ : ℚ) (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10940_valid endpointValue10941_valid endpointPass10940_10
theorem atomReplay10940 : Numerics.SpanFeatureBounds (atomOwner ⟨10940,by decide⟩) (atomSpan ⟨10940,by decide⟩) (atomLeft ⟨10940,by decide⟩) (atomRight ⟨10940,by decide⟩) := by
  have hs : atomSpan ⟨10940,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10940,by decide⟩ = (⟨61121159,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10940,by decide⟩ = (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10940_0_0j0
  · exact n10940_0_0j1
  · exact n10940_0_0j2
  · exact n10940_0_0j3
  · exact n10940_0_0j4
  · exact n10940_0_0j5
  · exact n10940_0_0j6
  · exact n10940_0_0j7
  · exact n10940_0_0j8
  · exact n10940_0_0j9
  · exact n10940_0_0j10
private theorem n10941_0_0j0 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t0
private theorem n10941_0_0j1 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t1
private theorem n10941_0_0j2 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t2
private theorem n10941_0_0j3 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t3
private theorem n10941_0_0j5 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t5
private theorem n10941_0_0j6 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10941_0_0v (fun _ => activeSpan138) n10941_0_0t6
private theorem n10941_0_0j7 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t7
private theorem n10941_0_0j8 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t8
private theorem n10941_0_0j9 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10941_0_0v (by simp) n10941_0_0t9
private theorem n10941_0_0j4 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion147.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10941_valid endpointValue10942_valid endpointPass10941_4
private theorem n10941_0_0j10 : SpanFeatureComponent (atomOwner ⟨10941,by decide⟩) 138 (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion395.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10941_valid endpointValue10942_valid endpointPass10941_10
theorem atomReplay10941 : Numerics.SpanFeatureBounds (atomOwner ⟨10941,by decide⟩) (atomSpan ⟨10941,by decide⟩) (atomLeft ⟨10941,by decide⟩) (atomRight ⟨10941,by decide⟩) := by
  have hs : atomSpan ⟨10941,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10941,by decide⟩ = (⟨1159050917,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10941,by decide⟩ = (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10941_0_0j0
  · exact n10941_0_0j1
  · exact n10941_0_0j2
  · exact n10941_0_0j3
  · exact n10941_0_0j4
  · exact n10941_0_0j5
  · exact n10941_0_0j6
  · exact n10941_0_0j7
  · exact n10941_0_0j8
  · exact n10941_0_0j9
  · exact n10941_0_0j10
private theorem n10942_0_0j0 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t0
private theorem n10942_0_0j1 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t1
private theorem n10942_0_0j2 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t2
private theorem n10942_0_0j3 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t3
private theorem n10942_0_0j4 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t4
private theorem n10942_0_0j5 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t5
private theorem n10942_0_0j6 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10942_0_0v (fun _ => activeSpan138) n10942_0_0t6
private theorem n10942_0_0j7 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t7
private theorem n10942_0_0j8 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t8
private theorem n10942_0_0j9 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t9
private theorem n10942_0_0j10 : SpanFeatureComponent (atomOwner ⟨10942,by decide⟩) 138 (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10942_0_0v (by simp) n10942_0_0t10
theorem atomReplay10942 : Numerics.SpanFeatureBounds (atomOwner ⟨10942,by decide⟩) (atomSpan ⟨10942,by decide⟩) (atomLeft ⟨10942,by decide⟩) (atomRight ⟨10942,by decide⟩) := by
  have hs : atomSpan ⟨10942,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10942,by decide⟩ = (⟨3911839651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10942,by decide⟩ = (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10942_0_0j0
  · exact n10942_0_0j1
  · exact n10942_0_0j2
  · exact n10942_0_0j3
  · exact n10942_0_0j4
  · exact n10942_0_0j5
  · exact n10942_0_0j6
  · exact n10942_0_0j7
  · exact n10942_0_0j8
  · exact n10942_0_0j9
  · exact n10942_0_0j10
private theorem n10943_0_0j0 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t0
private theorem n10943_0_0j1 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t1
private theorem n10943_0_0j2 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t2
private theorem n10943_0_0j3 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t3
private theorem n10943_0_0j5 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t5
private theorem n10943_0_0j6 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10943_0_0v (fun _ => activeSpan138) n10943_0_0t6
private theorem n10943_0_0j7 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t7
private theorem n10943_0_0j8 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t8
private theorem n10943_0_0j9 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10943_0_0v (by simp) n10943_0_0t9
private theorem n10943_0_0j4 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion148.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10943_valid endpointValue10944_valid endpointPass10943_4
private theorem n10943_0_0j10 : SpanFeatureComponent (atomOwner ⟨10943,by decide⟩) 138 (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) (⟨18110767,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion396.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10943_valid endpointValue10944_valid endpointPass10943_10
theorem atomReplay10943 : Numerics.SpanFeatureBounds (atomOwner ⟨10943,by decide⟩) (atomSpan ⟨10943,by decide⟩) (atomLeft ⟨10943,by decide⟩) (atomRight ⟨10943,by decide⟩) := by
  have hs : atomSpan ⟨10943,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10943,by decide⟩ = (⟨31295060749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10943,by decide⟩ = (⟨18110767,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10943_0_0j0
  · exact n10943_0_0j1
  · exact n10943_0_0j2
  · exact n10943_0_0j3
  · exact n10943_0_0j4
  · exact n10943_0_0j5
  · exact n10943_0_0j6
  · exact n10943_0_0j7
  · exact n10943_0_0j8
  · exact n10943_0_0j9
  · exact n10943_0_0j10

theorem replayPart341 : CoversIndices AtomReplayed 10912 10944 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10912 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10912
  · intro h
    exact atomReplay10913
  · intro h
    exact atomReplay10914
  · intro h
    exact atomReplay10915
  · intro h
    exact atomReplay10916
  · intro h
    exact atomReplay10917
  · intro h
    exact atomReplay10918
  · intro h
    exact atomReplay10919
  · intro h
    exact atomReplay10920
  · intro h
    exact atomReplay10921
  · intro h
    exact atomReplay10922
  · intro h
    exact atomReplay10923
  · intro h
    exact atomReplay10924
  · intro h
    exact atomReplay10925
  · intro h
    exact atomReplay10926
  · intro h
    exact atomReplay10927
  · intro h
    exact atomReplay10928
  · intro h
    exact atomReplay10929
  · intro h
    exact atomReplay10930
  · intro h
    exact atomReplay10931
  · intro h
    exact atomReplay10932
  · intro h
    exact atomReplay10933
  · intro h
    exact atomReplay10934
  · intro h
    exact atomReplay10935
  · intro h
    exact atomReplay10936
  · intro h
    exact atomReplay10937
  · intro h
    exact atomReplay10938
  · intro h
    exact atomReplay10939
  · intro h
    exact atomReplay10940
  · intro h
    exact atomReplay10941
  · intro h
    exact atomReplay10942
  · intro h
    exact atomReplay10943
end Frankl.CertificateFeature
