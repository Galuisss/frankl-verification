import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part077
import Frankl.CertificateFeatureReplay.Part075
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2464_0_0j0 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t0
private theorem n2464_0_0j1 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t1
private theorem n2464_0_0j2 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t2
private theorem n2464_0_0j3 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t3
private theorem n2464_0_0j5 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t5
private theorem n2464_0_0j6 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2464_0_0v (fun _ => activeSpan124) n2464_0_0t6
private theorem n2464_0_0j7 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t7
private theorem n2464_0_0j8 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t8
private theorem n2464_0_0j9 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2464_0_0v (by simp) n2464_0_0t9
private theorem n2464_0_0j4 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2464_valid endpointValue2465_valid endpointPass2464_4
private theorem n2464_0_0j10 : SpanFeatureComponent (atomOwner ⟨2464,by decide⟩) 124 (⟨5204513,8388608,by decide,by decide⟩ : ℚ) (⟨439138981,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2464_valid endpointValue2465_valid endpointPass2464_10
theorem atomReplay2464 : Numerics.SpanFeatureBounds (atomOwner ⟨2464,by decide⟩) (atomSpan ⟨2464,by decide⟩) (atomLeft ⟨2464,by decide⟩) (atomRight ⟨2464,by decide⟩) := by
  have hs : atomSpan ⟨2464,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2464,by decide⟩ = (⟨5204513,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2464,by decide⟩ = (⟨439138981,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2464_0_0j0
  · exact n2464_0_0j1
  · exact n2464_0_0j2
  · exact n2464_0_0j3
  · exact n2464_0_0j4
  · exact n2464_0_0j5
  · exact n2464_0_0j6
  · exact n2464_0_0j7
  · exact n2464_0_0j8
  · exact n2464_0_0j9
  · exact n2464_0_0j10
private theorem n2465_0_0j0 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t0
private theorem n2465_0_0j1 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t1
private theorem n2465_0_0j2 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t2
private theorem n2465_0_0j3 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t3
private theorem n2465_0_0j5 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t5
private theorem n2465_0_0j6 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2465_0_0v (fun _ => activeSpan124) n2465_0_0t6
private theorem n2465_0_0j7 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t7
private theorem n2465_0_0j8 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t8
private theorem n2465_0_0j9 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2465_0_0v (by simp) n2465_0_0t9
private theorem n2465_0_0j4 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2465_valid endpointValue2466_valid endpointPass2465_4
private theorem n2465_0_0j10 : SpanFeatureComponent (atomOwner ⟨2465,by decide⟩) 124 (⟨439138981,707788800,by decide,by decide⟩ : ℚ) (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2465_valid endpointValue2466_valid endpointPass2465_10
theorem atomReplay2465 : Numerics.SpanFeatureBounds (atomOwner ⟨2465,by decide⟩) (atomSpan ⟨2465,by decide⟩) (atomLeft ⟨2465,by decide⟩) (atomRight ⟨2465,by decide⟩) := by
  have hs : atomSpan ⟨2465,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2465,by decide⟩ = (⟨439138981,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2465,by decide⟩ = (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2465_0_0j0
  · exact n2465_0_0j1
  · exact n2465_0_0j2
  · exact n2465_0_0j3
  · exact n2465_0_0j4
  · exact n2465_0_0j5
  · exact n2465_0_0j6
  · exact n2465_0_0j7
  · exact n2465_0_0j8
  · exact n2465_0_0j9
  · exact n2465_0_0j10
private theorem n2466_0_0j0 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t0
private theorem n2466_0_0j1 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t1
private theorem n2466_0_0j2 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t2
private theorem n2466_0_0j3 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t3
private theorem n2466_0_0j5 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t5
private theorem n2466_0_0j6 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2466_0_0v (fun _ => activeSpan124) n2466_0_0t6
private theorem n2466_0_0j7 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t7
private theorem n2466_0_0j8 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t8
private theorem n2466_0_0j9 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2466_0_0v (by simp) n2466_0_0t9
private theorem n2466_0_0j4 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2466_valid endpointValue2467_valid endpointPass2466_4
private theorem n2466_0_0j10 : SpanFeatureComponent (atomOwner ⟨2466,by decide⟩) 124 (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) (⟨254141,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2466_valid endpointValue2467_valid endpointPass2466_10
theorem atomReplay2466 : Numerics.SpanFeatureBounds (atomOwner ⟨2466,by decide⟩) (atomSpan ⟨2466,by decide⟩) (atomLeft ⟨2466,by decide⟩) (atomRight ⟨2466,by decide⟩) := by
  have hs : atomSpan ⟨2466,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2466,by decide⟩ = (⟨3513178153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2466,by decide⟩ = (⟨254141,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2466_0_0j0
  · exact n2466_0_0j1
  · exact n2466_0_0j2
  · exact n2466_0_0j3
  · exact n2466_0_0j4
  · exact n2466_0_0j5
  · exact n2466_0_0j6
  · exact n2466_0_0j7
  · exact n2466_0_0j8
  · exact n2466_0_0j9
  · exact n2466_0_0j10
private theorem n2467_0_0j0 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t0
private theorem n2467_0_0j1 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t1
private theorem n2467_0_0j2 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t2
private theorem n2467_0_0j3 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t3
private theorem n2467_0_0j5 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t5
private theorem n2467_0_0j6 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2467_0_0v (fun _ => activeSpan124) n2467_0_0t6
private theorem n2467_0_0j7 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t7
private theorem n2467_0_0j8 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t8
private theorem n2467_0_0j9 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2467_0_0v (by simp) n2467_0_0t9
private theorem n2467_0_0j4 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2467_valid endpointValue2468_valid endpointPass2467_4
private theorem n2467_0_0j10 : SpanFeatureComponent (atomOwner ⟨2467,by decide⟩) 124 (⟨254141,409600,by decide,by decide⟩ : ℚ) (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2467_valid endpointValue2468_valid endpointPass2467_10
theorem atomReplay2467 : Numerics.SpanFeatureBounds (atomOwner ⟨2467,by decide⟩) (atomSpan ⟨2467,by decide⟩) (atomLeft ⟨2467,by decide⟩) (atomRight ⟨2467,by decide⟩) := by
  have hs : atomSpan ⟨2467,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2467,by decide⟩ = (⟨254141,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2467,by decide⟩ = (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2467_0_0j0
  · exact n2467_0_0j1
  · exact n2467_0_0j2
  · exact n2467_0_0j3
  · exact n2467_0_0j4
  · exact n2467_0_0j5
  · exact n2467_0_0j6
  · exact n2467_0_0j7
  · exact n2467_0_0j8
  · exact n2467_0_0j9
  · exact n2467_0_0j10
private theorem n2468_0_0j0 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t0
private theorem n2468_0_0j1 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t1
private theorem n2468_0_0j2 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t2
private theorem n2468_0_0j3 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t3
private theorem n2468_0_0j5 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t5
private theorem n2468_0_0j6 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2468_0_0v (fun _ => activeSpan124) n2468_0_0t6
private theorem n2468_0_0j7 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t7
private theorem n2468_0_0j8 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t8
private theorem n2468_0_0j9 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2468_0_0v (by simp) n2468_0_0t9
private theorem n2468_0_0j4 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2468_valid endpointValue2469_valid endpointPass2468_4
private theorem n2468_0_0j10 : SpanFeatureComponent (atomOwner ⟨2468,by decide⟩) 124 (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) (⟨17566907,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2468_valid endpointValue2469_valid endpointPass2468_10
theorem atomReplay2468 : Numerics.SpanFeatureBounds (atomOwner ⟨2468,by decide⟩) (atomSpan ⟨2468,by decide⟩) (atomLeft ⟨2468,by decide⟩) (atomRight ⟨2468,by decide⟩) := by
  have hs : atomSpan ⟨2468,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2468,by decide⟩ = (⟨702662587,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2468,by decide⟩ = (⟨17566907,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2468_0_0j0
  · exact n2468_0_0j1
  · exact n2468_0_0j2
  · exact n2468_0_0j3
  · exact n2468_0_0j4
  · exact n2468_0_0j5
  · exact n2468_0_0j6
  · exact n2468_0_0j7
  · exact n2468_0_0j8
  · exact n2468_0_0j9
  · exact n2468_0_0j10
private theorem n2469_0_0j0 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t0
private theorem n2469_0_0j1 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t1
private theorem n2469_0_0j2 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t2
private theorem n2469_0_0j3 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t3
private theorem n2469_0_0j5 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t5
private theorem n2469_0_0j6 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2469_0_0v (fun _ => activeSpan124) n2469_0_0t6
private theorem n2469_0_0j7 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t7
private theorem n2469_0_0j8 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t8
private theorem n2469_0_0j9 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2469_0_0v (by simp) n2469_0_0t9
private theorem n2469_0_0j4 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2469_valid endpointValue2470_valid endpointPass2469_4
private theorem n2469_0_0j10 : SpanFeatureComponent (atomOwner ⟨2469,by decide⟩) 124 (⟨17566907,28311552,by decide,by decide⟩ : ℚ) (⟨130127799,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2469_valid endpointValue2470_valid endpointPass2469_10
theorem atomReplay2469 : Numerics.SpanFeatureBounds (atomOwner ⟨2469,by decide⟩) (atomSpan ⟨2469,by decide⟩) (atomLeft ⟨2469,by decide⟩) (atomRight ⟨2469,by decide⟩) := by
  have hs : atomSpan ⟨2469,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2469,by decide⟩ = (⟨17566907,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2469,by decide⟩ = (⟨130127799,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2469_0_0j0
  · exact n2469_0_0j1
  · exact n2469_0_0j2
  · exact n2469_0_0j3
  · exact n2469_0_0j4
  · exact n2469_0_0j5
  · exact n2469_0_0j6
  · exact n2469_0_0j7
  · exact n2469_0_0j8
  · exact n2469_0_0j9
  · exact n2469_0_0j10
private theorem n2470_0_0j0 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t0
private theorem n2470_0_0j1 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t1
private theorem n2470_0_0j2 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t2
private theorem n2470_0_0j3 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t3
private theorem n2470_0_0j5 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t5
private theorem n2470_0_0j6 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2470_0_0v (fun _ => activeSpan124) n2470_0_0t6
private theorem n2470_0_0j7 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t7
private theorem n2470_0_0j8 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t8
private theorem n2470_0_0j9 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2470_0_0v (by simp) n2470_0_0t9
private theorem n2470_0_0j4 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2470_valid endpointValue2471_valid endpointPass2470_4
private theorem n2470_0_0j10 : SpanFeatureComponent (atomOwner ⟨2470,by decide⟩) 124 (⟨130127799,209715200,by decide,by decide⟩ : ℚ) (⟨54898757,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2470_valid endpointValue2471_valid endpointPass2470_10
theorem atomReplay2470 : Numerics.SpanFeatureBounds (atomOwner ⟨2470,by decide⟩) (atomSpan ⟨2470,by decide⟩) (atomLeft ⟨2470,by decide⟩) (atomRight ⟨2470,by decide⟩) := by
  have hs : atomSpan ⟨2470,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2470,by decide⟩ = (⟨130127799,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2470,by decide⟩ = (⟨54898757,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2470_0_0j0
  · exact n2470_0_0j1
  · exact n2470_0_0j2
  · exact n2470_0_0j3
  · exact n2470_0_0j4
  · exact n2470_0_0j5
  · exact n2470_0_0j6
  · exact n2470_0_0j7
  · exact n2470_0_0j8
  · exact n2470_0_0j9
  · exact n2470_0_0j10
private theorem n2471_0_0j0 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t0
private theorem n2471_0_0j1 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t1
private theorem n2471_0_0j2 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t2
private theorem n2471_0_0j3 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t3
private theorem n2471_0_0j5 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t5
private theorem n2471_0_0j6 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2471_0_0v (fun _ => activeSpan124) n2471_0_0t6
private theorem n2471_0_0j7 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t7
private theorem n2471_0_0j8 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t8
private theorem n2471_0_0j9 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2471_0_0v (by simp) n2471_0_0t9
private theorem n2471_0_0j4 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2471_valid endpointValue2472_valid endpointPass2471_4
private theorem n2471_0_0j10 : SpanFeatureComponent (atomOwner ⟨2471,by decide⟩) 124 (⟨54898757,88473600,by decide,by decide⟩ : ℚ) (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2471_valid endpointValue2472_valid endpointPass2471_10
theorem atomReplay2471 : Numerics.SpanFeatureBounds (atomOwner ⟨2471,by decide⟩) (atomSpan ⟨2471,by decide⟩) (atomLeft ⟨2471,by decide⟩) (atomRight ⟨2471,by decide⟩) := by
  have hs : atomSpan ⟨2471,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2471,by decide⟩ = (⟨54898757,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2471,by decide⟩ = (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2471_0_0j0
  · exact n2471_0_0j1
  · exact n2471_0_0j2
  · exact n2471_0_0j3
  · exact n2471_0_0j4
  · exact n2471_0_0j5
  · exact n2471_0_0j6
  · exact n2471_0_0j7
  · exact n2471_0_0j8
  · exact n2471_0_0j9
  · exact n2471_0_0j10
private theorem n2472_0_0j0 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t0
private theorem n2472_0_0j1 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t1
private theorem n2472_0_0j2 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t2
private theorem n2472_0_0j3 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t3
private theorem n2472_0_0j5 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t5
private theorem n2472_0_0j6 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2472_0_0v (fun _ => activeSpan124) n2472_0_0t6
private theorem n2472_0_0j7 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t7
private theorem n2472_0_0j8 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t8
private theorem n2472_0_0j9 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2472_0_0v (by simp) n2472_0_0t9
private theorem n2472_0_0j4 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2472_valid endpointValue2473_valid endpointPass2472_4
private theorem n2472_0_0j10 : SpanFeatureComponent (atomOwner ⟨2472,by decide⟩) 124 (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) (⟨3253391,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2472_valid endpointValue2473_valid endpointPass2472_10
theorem atomReplay2472 : Numerics.SpanFeatureBounds (atomOwner ⟨2472,by decide⟩) (atomSpan ⟨2472,by decide⟩) (atomLeft ⟨2472,by decide⟩) (atomRight ⟨2472,by decide⟩) := by
  have hs : atomSpan ⟨2472,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2472,by decide⟩ = (⟨3513591019,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2472,by decide⟩ = (⟨3253391,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2472_0_0j0
  · exact n2472_0_0j1
  · exact n2472_0_0j2
  · exact n2472_0_0j3
  · exact n2472_0_0j4
  · exact n2472_0_0j5
  · exact n2472_0_0j6
  · exact n2472_0_0j7
  · exact n2472_0_0j8
  · exact n2472_0_0j9
  · exact n2472_0_0j10
private theorem n2473_0_0j0 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t0
private theorem n2473_0_0j1 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t1
private theorem n2473_0_0j2 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t2
private theorem n2473_0_0j3 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t3
private theorem n2473_0_0j5 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t5
private theorem n2473_0_0j6 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2473_0_0v (fun _ => activeSpan124) n2473_0_0t6
private theorem n2473_0_0j7 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t7
private theorem n2473_0_0j8 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t8
private theorem n2473_0_0j9 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2473_0_0v (by simp) n2473_0_0t9
private theorem n2473_0_0j4 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2473_valid endpointValue2474_valid endpointPass2473_4
private theorem n2473_0_0j10 : SpanFeatureComponent (atomOwner ⟨2473,by decide⟩) 124 (⟨3253391,5242880,by decide,by decide⟩ : ℚ) (⟨140549369,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2473_valid endpointValue2474_valid endpointPass2473_10
theorem atomReplay2473 : Numerics.SpanFeatureBounds (atomOwner ⟨2473,by decide⟩) (atomSpan ⟨2473,by decide⟩) (atomLeft ⟨2473,by decide⟩) (atomRight ⟨2473,by decide⟩) := by
  have hs : atomSpan ⟨2473,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2473,by decide⟩ = (⟨3253391,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2473,by decide⟩ = (⟨140549369,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2473_0_0j0
  · exact n2473_0_0j1
  · exact n2473_0_0j2
  · exact n2473_0_0j3
  · exact n2473_0_0j4
  · exact n2473_0_0j5
  · exact n2473_0_0j6
  · exact n2473_0_0j7
  · exact n2473_0_0j8
  · exact n2473_0_0j9
  · exact n2473_0_0j10
private theorem n2474_0_0j0 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t0
private theorem n2474_0_0j1 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t1
private theorem n2474_0_0j2 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t2
private theorem n2474_0_0j3 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t3
private theorem n2474_0_0j5 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t5
private theorem n2474_0_0j6 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2474_0_0v (fun _ => activeSpan124) n2474_0_0t6
private theorem n2474_0_0j7 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t7
private theorem n2474_0_0j8 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t8
private theorem n2474_0_0j9 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2474_0_0v (by simp) n2474_0_0t9
private theorem n2474_0_0j4 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2474_valid endpointValue2475_valid endpointPass2474_4
private theorem n2474_0_0j10 : SpanFeatureComponent (atomOwner ⟨2474,by decide⟩) 124 (⟨140549369,226492416,by decide,by decide⟩ : ℚ) (⟨857863,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2474_valid endpointValue2475_valid endpointPass2474_10
theorem atomReplay2474 : Numerics.SpanFeatureBounds (atomOwner ⟨2474,by decide⟩) (atomSpan ⟨2474,by decide⟩) (atomLeft ⟨2474,by decide⟩) (atomRight ⟨2474,by decide⟩) := by
  have hs : atomSpan ⟨2474,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2474,by decide⟩ = (⟨140549369,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2474,by decide⟩ = (⟨857863,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2474_0_0j0
  · exact n2474_0_0j1
  · exact n2474_0_0j2
  · exact n2474_0_0j3
  · exact n2474_0_0j4
  · exact n2474_0_0j5
  · exact n2474_0_0j6
  · exact n2474_0_0j7
  · exact n2474_0_0j8
  · exact n2474_0_0j9
  · exact n2474_0_0j10
private theorem n2475_0_0j0 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t0
private theorem n2475_0_0j1 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t1
private theorem n2475_0_0j2 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t2
private theorem n2475_0_0j3 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t3
private theorem n2475_0_0j5 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t5
private theorem n2475_0_0j6 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2475_0_0v (fun _ => activeSpan124) n2475_0_0t6
private theorem n2475_0_0j7 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t7
private theorem n2475_0_0j8 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t8
private theorem n2475_0_0j9 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2475_0_0v (by simp) n2475_0_0t9
private theorem n2475_0_0j4 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2475_valid endpointValue2476_valid endpointPass2475_4
private theorem n2475_0_0j10 : SpanFeatureComponent (atomOwner ⟨2475,by decide⟩) 124 (⟨857863,1382400,by decide,by decide⟩ : ℚ) (⟨130143709,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2475_valid endpointValue2476_valid endpointPass2475_10
theorem atomReplay2475 : Numerics.SpanFeatureBounds (atomOwner ⟨2475,by decide⟩) (atomSpan ⟨2475,by decide⟩) (atomLeft ⟨2475,by decide⟩) (atomRight ⟨2475,by decide⟩) := by
  have hs : atomSpan ⟨2475,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2475,by decide⟩ = (⟨857863,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2475,by decide⟩ = (⟨130143709,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2475_0_0j0
  · exact n2475_0_0j1
  · exact n2475_0_0j2
  · exact n2475_0_0j3
  · exact n2475_0_0j4
  · exact n2475_0_0j5
  · exact n2475_0_0j6
  · exact n2475_0_0j7
  · exact n2475_0_0j8
  · exact n2475_0_0j9
  · exact n2475_0_0j10
private theorem n2476_0_0j0 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t0
private theorem n2476_0_0j1 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t1
private theorem n2476_0_0j2 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t2
private theorem n2476_0_0j3 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t3
private theorem n2476_0_0j5 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t5
private theorem n2476_0_0j6 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2476_0_0v (fun _ => activeSpan124) n2476_0_0t6
private theorem n2476_0_0j7 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t7
private theorem n2476_0_0j8 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t8
private theorem n2476_0_0j9 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2476_0_0v (by simp) n2476_0_0t9
private theorem n2476_0_0j4 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2476_valid endpointValue2477_valid endpointPass2476_4
private theorem n2476_0_0j10 : SpanFeatureComponent (atomOwner ⟨2476,by decide⟩) 124 (⟨130143709,209715200,by decide,by decide⟩ : ℚ) (⟨439244263,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2476_valid endpointValue2477_valid endpointPass2476_10
theorem atomReplay2476 : Numerics.SpanFeatureBounds (atomOwner ⟨2476,by decide⟩) (atomSpan ⟨2476,by decide⟩) (atomLeft ⟨2476,by decide⟩) (atomRight ⟨2476,by decide⟩) := by
  have hs : atomSpan ⟨2476,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2476,by decide⟩ = (⟨130143709,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2476,by decide⟩ = (⟨439244263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2476_0_0j0
  · exact n2476_0_0j1
  · exact n2476_0_0j2
  · exact n2476_0_0j3
  · exact n2476_0_0j4
  · exact n2476_0_0j5
  · exact n2476_0_0j6
  · exact n2476_0_0j7
  · exact n2476_0_0j8
  · exact n2476_0_0j9
  · exact n2476_0_0j10
private theorem n2477_0_0j0 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t0
private theorem n2477_0_0j1 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t1
private theorem n2477_0_0j2 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t2
private theorem n2477_0_0j3 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t3
private theorem n2477_0_0j5 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t5
private theorem n2477_0_0j6 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2477_0_0v (fun _ => activeSpan124) n2477_0_0t6
private theorem n2477_0_0j7 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t7
private theorem n2477_0_0j8 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t8
private theorem n2477_0_0j9 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2477_0_0v (by simp) n2477_0_0t9
private theorem n2477_0_0j4 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2477_valid endpointValue2478_valid endpointPass2477_4
private theorem n2477_0_0j10 : SpanFeatureComponent (atomOwner ⟨2477,by decide⟩) 124 (⟨439244263,707788800,by decide,by decide⟩ : ℚ) (⟨140561149,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2477_valid endpointValue2478_valid endpointPass2477_10
theorem atomReplay2477 : Numerics.SpanFeatureBounds (atomOwner ⟨2477,by decide⟩) (atomSpan ⟨2477,by decide⟩) (atomLeft ⟨2477,by decide⟩) (atomRight ⟨2477,by decide⟩) := by
  have hs : atomSpan ⟨2477,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2477,by decide⟩ = (⟨439244263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2477,by decide⟩ = (⟨140561149,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2477_0_0j0
  · exact n2477_0_0j1
  · exact n2477_0_0j2
  · exact n2477_0_0j3
  · exact n2477_0_0j4
  · exact n2477_0_0j5
  · exact n2477_0_0j6
  · exact n2477_0_0j7
  · exact n2477_0_0j8
  · exact n2477_0_0j9
  · exact n2477_0_0j10
private theorem n2478_0_0j0 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t0
private theorem n2478_0_0j1 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t1
private theorem n2478_0_0j2 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t2
private theorem n2478_0_0j3 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t3
private theorem n2478_0_0j5 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t5
private theorem n2478_0_0j6 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2478_0_0v (fun _ => activeSpan124) n2478_0_0t6
private theorem n2478_0_0j7 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t7
private theorem n2478_0_0j8 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t8
private theorem n2478_0_0j9 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2478_0_0v (by simp) n2478_0_0t9
private theorem n2478_0_0j4 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2478_valid endpointValue2479_valid endpointPass2478_4
private theorem n2478_0_0j10 : SpanFeatureComponent (atomOwner ⟨2478,by decide⟩) 124 (⟨140561149,226492416,by decide,by decide⟩ : ℚ) (⟨81345,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2478_valid endpointValue2479_valid endpointPass2478_10
theorem atomReplay2478 : Numerics.SpanFeatureBounds (atomOwner ⟨2478,by decide⟩) (atomSpan ⟨2478,by decide⟩) (atomLeft ⟨2478,by decide⟩) (atomRight ⟨2478,by decide⟩) := by
  have hs : atomSpan ⟨2478,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2478,by decide⟩ = (⟨140561149,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2478,by decide⟩ = (⟨81345,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2478_0_0j0
  · exact n2478_0_0j1
  · exact n2478_0_0j2
  · exact n2478_0_0j3
  · exact n2478_0_0j4
  · exact n2478_0_0j5
  · exact n2478_0_0j6
  · exact n2478_0_0j7
  · exact n2478_0_0j8
  · exact n2478_0_0j9
  · exact n2478_0_0j10
private theorem n2479_0_0j0 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t0
private theorem n2479_0_0j1 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t1
private theorem n2479_0_0j2 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t2
private theorem n2479_0_0j3 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t3
private theorem n2479_0_0j5 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t5
private theorem n2479_0_0j6 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2479_0_0v (fun _ => activeSpan124) n2479_0_0t6
private theorem n2479_0_0j7 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t7
private theorem n2479_0_0j8 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t8
private theorem n2479_0_0j9 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2479_0_0v (by simp) n2479_0_0t9
private theorem n2479_0_0j4 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2479_valid endpointValue2480_valid endpointPass2479_4
private theorem n2479_0_0j10 : SpanFeatureComponent (atomOwner ⟨2479,by decide⟩) 124 (⟨81345,131072,by decide,by decide⟩ : ℚ) (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2479_valid endpointValue2480_valid endpointPass2479_10
theorem atomReplay2479 : Numerics.SpanFeatureBounds (atomOwner ⟨2479,by decide⟩) (atomSpan ⟨2479,by decide⟩) (atomLeft ⟨2479,by decide⟩) (atomRight ⟨2479,by decide⟩) := by
  have hs : atomSpan ⟨2479,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2479,by decide⟩ = (⟨81345,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2479,by decide⟩ = (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2479_0_0j0
  · exact n2479_0_0j1
  · exact n2479_0_0j2
  · exact n2479_0_0j3
  · exact n2479_0_0j4
  · exact n2479_0_0j5
  · exact n2479_0_0j6
  · exact n2479_0_0j7
  · exact n2479_0_0j8
  · exact n2479_0_0j9
  · exact n2479_0_0j10
private theorem n2480_0_0j0 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t0
private theorem n2480_0_0j1 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t1
private theorem n2480_0_0j2 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t2
private theorem n2480_0_0j3 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t3
private theorem n2480_0_0j5 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t5
private theorem n2480_0_0j6 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2480_0_0v (fun _ => activeSpan124) n2480_0_0t6
private theorem n2480_0_0j7 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t7
private theorem n2480_0_0j8 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t8
private theorem n2480_0_0j9 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2480_0_0v (by simp) n2480_0_0t9
private theorem n2480_0_0j4 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2480_valid endpointValue2481_valid endpointPass2480_4
private theorem n2480_0_0j10 : SpanFeatureComponent (atomOwner ⟨2480,by decide⟩) 124 (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) (⟨439282061,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2480_valid endpointValue2481_valid endpointPass2480_10
theorem atomReplay2480 : Numerics.SpanFeatureBounds (atomOwner ⟨2480,by decide⟩) (atomSpan ⟨2480,by decide⟩) (atomLeft ⟨2480,by decide⟩) (atomRight ⟨2480,by decide⟩) := by
  have hs : atomSpan ⟨2480,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2480,by decide⟩ = (⟨3514179923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2480,by decide⟩ = (⟨439282061,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2480_0_0j0
  · exact n2480_0_0j1
  · exact n2480_0_0j2
  · exact n2480_0_0j3
  · exact n2480_0_0j4
  · exact n2480_0_0j5
  · exact n2480_0_0j6
  · exact n2480_0_0j7
  · exact n2480_0_0j8
  · exact n2480_0_0j9
  · exact n2480_0_0j10
private theorem n2481_0_0j0 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t0
private theorem n2481_0_0j1 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t1
private theorem n2481_0_0j2 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t2
private theorem n2481_0_0j3 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t3
private theorem n2481_0_0j5 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t5
private theorem n2481_0_0j6 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2481_0_0v (fun _ => activeSpan124) n2481_0_0t6
private theorem n2481_0_0j7 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t7
private theorem n2481_0_0j8 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t8
private theorem n2481_0_0j9 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2481_0_0v (by simp) n2481_0_0t9
private theorem n2481_0_0j4 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2481_valid endpointValue2482_valid endpointPass2481_4
private theorem n2481_0_0j10 : SpanFeatureComponent (atomOwner ⟨2481,by decide⟩) 124 (⟨439282061,707788800,by decide,by decide⟩ : ℚ) (⟨130160507,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2481_valid endpointValue2482_valid endpointPass2481_10
theorem atomReplay2481 : Numerics.SpanFeatureBounds (atomOwner ⟨2481,by decide⟩) (atomSpan ⟨2481,by decide⟩) (atomLeft ⟨2481,by decide⟩) (atomRight ⟨2481,by decide⟩) := by
  have hs : atomSpan ⟨2481,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2481,by decide⟩ = (⟨439282061,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2481,by decide⟩ = (⟨130160507,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2481_0_0j0
  · exact n2481_0_0j1
  · exact n2481_0_0j2
  · exact n2481_0_0j3
  · exact n2481_0_0j4
  · exact n2481_0_0j5
  · exact n2481_0_0j6
  · exact n2481_0_0j7
  · exact n2481_0_0j8
  · exact n2481_0_0j9
  · exact n2481_0_0j10
private theorem n2482_0_0j0 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t0
private theorem n2482_0_0j1 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t1
private theorem n2482_0_0j2 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t2
private theorem n2482_0_0j3 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t3
private theorem n2482_0_0j5 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t5
private theorem n2482_0_0j6 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2482_0_0v (fun _ => activeSpan124) n2482_0_0t6
private theorem n2482_0_0j7 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t7
private theorem n2482_0_0j8 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t8
private theorem n2482_0_0j9 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2482_0_0v (by simp) n2482_0_0t9
private theorem n2482_0_0j4 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2482_valid endpointValue2483_valid endpointPass2482_4
private theorem n2482_0_0j10 : SpanFeatureComponent (atomOwner ⟨2482,by decide⟩) 124 (⟨130160507,209715200,by decide,by decide⟩ : ℚ) (⟨1372817,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2482_valid endpointValue2483_valid endpointPass2482_10
theorem atomReplay2482 : Numerics.SpanFeatureBounds (atomOwner ⟨2482,by decide⟩) (atomSpan ⟨2482,by decide⟩) (atomLeft ⟨2482,by decide⟩) (atomRight ⟨2482,by decide⟩) := by
  have hs : atomSpan ⟨2482,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2482,by decide⟩ = (⟨130160507,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2482,by decide⟩ = (⟨1372817,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2482_0_0j0
  · exact n2482_0_0j1
  · exact n2482_0_0j2
  · exact n2482_0_0j3
  · exact n2482_0_0j4
  · exact n2482_0_0j5
  · exact n2482_0_0j6
  · exact n2482_0_0j7
  · exact n2482_0_0j8
  · exact n2482_0_0j9
  · exact n2482_0_0j10
private theorem n2483_0_0j0 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t0
private theorem n2483_0_0j1 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t1
private theorem n2483_0_0j2 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t2
private theorem n2483_0_0j3 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t3
private theorem n2483_0_0j5 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t5
private theorem n2483_0_0j6 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2483_0_0v (fun _ => activeSpan124) n2483_0_0t6
private theorem n2483_0_0j7 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t7
private theorem n2483_0_0j8 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t8
private theorem n2483_0_0j9 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2483_0_0v (by simp) n2483_0_0t9
private theorem n2483_0_0j4 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2483_valid endpointValue2484_valid endpointPass2483_4
private theorem n2483_0_0j10 : SpanFeatureComponent (atomOwner ⟨2483,by decide⟩) 124 (⟨1372817,2211840,by decide,by decide⟩ : ℚ) (⟨140579599,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2483_valid endpointValue2484_valid endpointPass2483_10
theorem atomReplay2483 : Numerics.SpanFeatureBounds (atomOwner ⟨2483,by decide⟩) (atomSpan ⟨2483,by decide⟩) (atomLeft ⟨2483,by decide⟩) (atomRight ⟨2483,by decide⟩) := by
  have hs : atomSpan ⟨2483,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2483,by decide⟩ = (⟨1372817,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2483,by decide⟩ = (⟨140579599,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2483_0_0j0
  · exact n2483_0_0j1
  · exact n2483_0_0j2
  · exact n2483_0_0j3
  · exact n2483_0_0j4
  · exact n2483_0_0j5
  · exact n2483_0_0j6
  · exact n2483_0_0j7
  · exact n2483_0_0j8
  · exact n2483_0_0j9
  · exact n2483_0_0j10
private theorem n2484_0_0j0 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t0
private theorem n2484_0_0j1 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t1
private theorem n2484_0_0j2 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t2
private theorem n2484_0_0j3 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t3
private theorem n2484_0_0j5 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t5
private theorem n2484_0_0j6 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2484_0_0v (fun _ => activeSpan124) n2484_0_0t6
private theorem n2484_0_0j7 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t7
private theorem n2484_0_0j8 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t8
private theorem n2484_0_0j9 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2484_0_0v (by simp) n2484_0_0t9
private theorem n2484_0_0j4 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2484_valid endpointValue2485_valid endpointPass2484_4
private theorem n2484_0_0j10 : SpanFeatureComponent (atomOwner ⟨2484,by decide⟩) 124 (⟨140579599,226492416,by decide,by decide⟩ : ℚ) (⟨16271153,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2484_valid endpointValue2485_valid endpointPass2484_10
theorem atomReplay2484 : Numerics.SpanFeatureBounds (atomOwner ⟨2484,by decide⟩) (atomSpan ⟨2484,by decide⟩) (atomLeft ⟨2484,by decide⟩) (atomRight ⟨2484,by decide⟩) := by
  have hs : atomSpan ⟨2484,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2484,by decide⟩ = (⟨140579599,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2484,by decide⟩ = (⟨16271153,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2484_0_0j0
  · exact n2484_0_0j1
  · exact n2484_0_0j2
  · exact n2484_0_0j3
  · exact n2484_0_0j4
  · exact n2484_0_0j5
  · exact n2484_0_0j6
  · exact n2484_0_0j7
  · exact n2484_0_0j8
  · exact n2484_0_0j9
  · exact n2484_0_0j10
private theorem n2485_0_0j0 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t0
private theorem n2485_0_0j1 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t1
private theorem n2485_0_0j2 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t2
private theorem n2485_0_0j3 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t3
private theorem n2485_0_0j5 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t5
private theorem n2485_0_0j6 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2485_0_0v (fun _ => activeSpan124) n2485_0_0t6
private theorem n2485_0_0j7 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t7
private theorem n2485_0_0j8 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t8
private theorem n2485_0_0j9 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2485_0_0v (by simp) n2485_0_0t9
private theorem n2485_0_0j4 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2485_valid endpointValue2486_valid endpointPass2485_4
private theorem n2485_0_0j10 : SpanFeatureComponent (atomOwner ⟨2485,by decide⟩) 124 (⟨16271153,26214400,by decide,by decide⟩ : ℚ) (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2485_valid endpointValue2486_valid endpointPass2485_10
theorem atomReplay2485 : Numerics.SpanFeatureBounds (atomOwner ⟨2485,by decide⟩) (atomSpan ⟨2485,by decide⟩) (atomLeft ⟨2485,by decide⟩) (atomRight ⟨2485,by decide⟩) := by
  have hs : atomSpan ⟨2485,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2485,by decide⟩ = (⟨16271153,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2485,by decide⟩ = (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2485_0_0j0
  · exact n2485_0_0j1
  · exact n2485_0_0j2
  · exact n2485_0_0j3
  · exact n2485_0_0j4
  · exact n2485_0_0j5
  · exact n2485_0_0j6
  · exact n2485_0_0j7
  · exact n2485_0_0j8
  · exact n2485_0_0j9
  · exact n2485_0_0j10
private theorem n2486_0_0j0 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t0
private theorem n2486_0_0j1 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t1
private theorem n2486_0_0j2 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t2
private theorem n2486_0_0j3 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t3
private theorem n2486_0_0j5 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t5
private theorem n2486_0_0j6 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2486_0_0v (fun _ => activeSpan124) n2486_0_0t6
private theorem n2486_0_0j7 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t7
private theorem n2486_0_0j8 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t8
private theorem n2486_0_0j9 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2486_0_0v (by simp) n2486_0_0t9
private theorem n2486_0_0j4 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2486_valid endpointValue2487_valid endpointPass2486_4
private theorem n2486_0_0j10 : SpanFeatureComponent (atomOwner ⟨2486,by decide⟩) 124 (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) (⟨54917641,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2486_valid endpointValue2487_valid endpointPass2486_10
theorem atomReplay2486 : Numerics.SpanFeatureBounds (atomOwner ⟨2486,by decide⟩) (atomSpan ⟨2486,by decide⟩) (atomLeft ⟨2486,by decide⟩) (atomRight ⟨2486,by decide⟩) := by
  have hs : atomSpan ⟨2486,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2486,by decide⟩ = (⟨3514648733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2486,by decide⟩ = (⟨54917641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2486_0_0j0
  · exact n2486_0_0j1
  · exact n2486_0_0j2
  · exact n2486_0_0j3
  · exact n2486_0_0j4
  · exact n2486_0_0j5
  · exact n2486_0_0j6
  · exact n2486_0_0j7
  · exact n2486_0_0j8
  · exact n2486_0_0j9
  · exact n2486_0_0j10
private theorem n2487_0_0j0 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t0
private theorem n2487_0_0j1 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t1
private theorem n2487_0_0j2 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t2
private theorem n2487_0_0j3 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t3
private theorem n2487_0_0j5 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t5
private theorem n2487_0_0j6 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2487_0_0v (fun _ => activeSpan124) n2487_0_0t6
private theorem n2487_0_0j7 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t7
private theorem n2487_0_0j8 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t8
private theorem n2487_0_0j9 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2487_0_0v (by simp) n2487_0_0t9
private theorem n2487_0_0j4 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2487_valid endpointValue2488_valid endpointPass2487_4
private theorem n2487_0_0j10 : SpanFeatureComponent (atomOwner ⟨2487,by decide⟩) 124 (⟨54917641,88473600,by decide,by decide⟩ : ℚ) (⟨26035629,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2487_valid endpointValue2488_valid endpointPass2487_10
theorem atomReplay2487 : Numerics.SpanFeatureBounds (atomOwner ⟨2487,by decide⟩) (atomSpan ⟨2487,by decide⟩) (atomLeft ⟨2487,by decide⟩) (atomRight ⟨2487,by decide⟩) := by
  have hs : atomSpan ⟨2487,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2487,by decide⟩ = (⟨54917641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2487,by decide⟩ = (⟨26035629,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2487_0_0j0
  · exact n2487_0_0j1
  · exact n2487_0_0j2
  · exact n2487_0_0j3
  · exact n2487_0_0j4
  · exact n2487_0_0j5
  · exact n2487_0_0j6
  · exact n2487_0_0j7
  · exact n2487_0_0j8
  · exact n2487_0_0j9
  · exact n2487_0_0j10
private theorem n2488_0_0j0 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t0
private theorem n2488_0_0j1 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t1
private theorem n2488_0_0j2 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t2
private theorem n2488_0_0j3 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t3
private theorem n2488_0_0j5 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t5
private theorem n2488_0_0j6 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2488_0_0v (fun _ => activeSpan124) n2488_0_0t6
private theorem n2488_0_0j7 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t7
private theorem n2488_0_0j8 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t8
private theorem n2488_0_0j9 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2488_0_0v (by simp) n2488_0_0t9
private theorem n2488_0_0j4 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2488_valid endpointValue2489_valid endpointPass2488_4
private theorem n2488_0_0j10 : SpanFeatureComponent (atomOwner ⟨2488,by decide⟩) 124 (⟨26035629,41943040,by decide,by decide⟩ : ℚ) (⟨17574457,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2488_valid endpointValue2489_valid endpointPass2488_10
theorem atomReplay2488 : Numerics.SpanFeatureBounds (atomOwner ⟨2488,by decide⟩) (atomSpan ⟨2488,by decide⟩) (atomLeft ⟨2488,by decide⟩) (atomRight ⟨2488,by decide⟩) := by
  have hs : atomSpan ⟨2488,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2488,by decide⟩ = (⟨26035629,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2488,by decide⟩ = (⟨17574457,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2488_0_0j0
  · exact n2488_0_0j1
  · exact n2488_0_0j2
  · exact n2488_0_0j3
  · exact n2488_0_0j4
  · exact n2488_0_0j5
  · exact n2488_0_0j6
  · exact n2488_0_0j7
  · exact n2488_0_0j8
  · exact n2488_0_0j9
  · exact n2488_0_0j10
private theorem n2489_0_0j0 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t0
private theorem n2489_0_0j1 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t1
private theorem n2489_0_0j2 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t2
private theorem n2489_0_0j3 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t3
private theorem n2489_0_0j5 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t5
private theorem n2489_0_0j6 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2489_0_0v (fun _ => activeSpan124) n2489_0_0t6
private theorem n2489_0_0j7 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t7
private theorem n2489_0_0j8 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t8
private theorem n2489_0_0j9 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2489_0_0v (by simp) n2489_0_0t9
private theorem n2489_0_0j4 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2489_valid endpointValue2490_valid endpointPass2489_4
private theorem n2489_0_0j10 : SpanFeatureComponent (atomOwner ⟨2489,by decide⟩) 124 (⟨17574457,28311552,by decide,by decide⟩ : ℚ) (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2489_valid endpointValue2490_valid endpointPass2489_10
theorem atomReplay2489 : Numerics.SpanFeatureBounds (atomOwner ⟨2489,by decide⟩) (atomSpan ⟨2489,by decide⟩) (atomLeft ⟨2489,by decide⟩) (atomRight ⟨2489,by decide⟩) := by
  have hs : atomSpan ⟨2489,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2489,by decide⟩ = (⟨17574457,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2489,by decide⟩ = (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2489_0_0j0
  · exact n2489_0_0j1
  · exact n2489_0_0j2
  · exact n2489_0_0j3
  · exact n2489_0_0j4
  · exact n2489_0_0j5
  · exact n2489_0_0j6
  · exact n2489_0_0j7
  · exact n2489_0_0j8
  · exact n2489_0_0j9
  · exact n2489_0_0j10
private theorem n2490_0_0j0 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t0
private theorem n2490_0_0j1 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t1
private theorem n2490_0_0j2 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t2
private theorem n2490_0_0j3 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t3
private theorem n2490_0_0j5 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t5
private theorem n2490_0_0j6 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2490_0_0v (fun _ => activeSpan124) n2490_0_0t6
private theorem n2490_0_0j7 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t7
private theorem n2490_0_0j8 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t8
private theorem n2490_0_0j9 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2490_0_0v (by simp) n2490_0_0t9
private theorem n2490_0_0j4 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2490_valid endpointValue2491_valid endpointPass2490_4
private theorem n2490_0_0j10 : SpanFeatureComponent (atomOwner ⟨2490,by decide⟩) 124 (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) (⟨3973,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2490_valid endpointValue2491_valid endpointPass2490_10
theorem atomReplay2490 : Numerics.SpanFeatureBounds (atomOwner ⟨2490,by decide⟩) (atomSpan ⟨2490,by decide⟩) (atomLeft ⟨2490,by decide⟩) (atomRight ⟨2490,by decide⟩) := by
  have hs : atomSpan ⟨2490,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2490,by decide⟩ = (⟨3514973473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2490,by decide⟩ = (⟨3973,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2490_0_0j0
  · exact n2490_0_0j1
  · exact n2490_0_0j2
  · exact n2490_0_0j3
  · exact n2490_0_0j4
  · exact n2490_0_0j5
  · exact n2490_0_0j6
  · exact n2490_0_0j7
  · exact n2490_0_0j8
  · exact n2490_0_0j9
  · exact n2490_0_0j10
private theorem n2491_0_0j0 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t0
private theorem n2491_0_0j1 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t1
private theorem n2491_0_0j2 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t2
private theorem n2491_0_0j3 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t3
private theorem n2491_0_0j5 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t5
private theorem n2491_0_0j6 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2491_0_0v (fun _ => activeSpan124) n2491_0_0t6
private theorem n2491_0_0j7 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t7
private theorem n2491_0_0j8 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t8
private theorem n2491_0_0j9 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2491_0_0v (by simp) n2491_0_0t9
private theorem n2491_0_0j4 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2491_valid endpointValue2492_valid endpointPass2491_4
private theorem n2491_0_0j10 : SpanFeatureComponent (atomOwner ⟨2491,by decide⟩) 124 (⟨3973,6400,by decide,by decide⟩ : ℚ) (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2491_valid endpointValue2492_valid endpointPass2491_10
theorem atomReplay2491 : Numerics.SpanFeatureBounds (atomOwner ⟨2491,by decide⟩) (atomSpan ⟨2491,by decide⟩) (atomLeft ⟨2491,by decide⟩) (atomRight ⟨2491,by decide⟩) := by
  have hs : atomSpan ⟨2491,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2491,by decide⟩ = (⟨3973,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2491,by decide⟩ = (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2491_0_0j0
  · exact n2491_0_0j1
  · exact n2491_0_0j2
  · exact n2491_0_0j3
  · exact n2491_0_0j4
  · exact n2491_0_0j5
  · exact n2491_0_0j6
  · exact n2491_0_0j7
  · exact n2491_0_0j8
  · exact n2491_0_0j9
  · exact n2491_0_0j10
private theorem n2492_0_0j0 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t0
private theorem n2492_0_0j1 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t1
private theorem n2492_0_0j2 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t2
private theorem n2492_0_0j3 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t3
private theorem n2492_0_0j5 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t5
private theorem n2492_0_0j6 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2492_0_0v (fun _ => activeSpan124) n2492_0_0t6
private theorem n2492_0_0j7 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t7
private theorem n2492_0_0j8 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t8
private theorem n2492_0_0j9 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2492_0_0v (by simp) n2492_0_0t9
private theorem n2492_0_0j4 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2492_valid endpointValue2493_valid endpointPass2492_4
private theorem n2492_0_0j10 : SpanFeatureComponent (atomOwner ⟨2492,by decide⟩) 124 (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) (⟨87880579,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2492_valid endpointValue2493_valid endpointPass2492_10
theorem atomReplay2492 : Numerics.SpanFeatureBounds (atomOwner ⟨2492,by decide⟩) (atomSpan ⟨2492,by decide⟩) (atomLeft ⟨2492,by decide⟩) (atomRight ⟨2492,by decide⟩) := by
  have hs : atomSpan ⟨2492,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2492,by decide⟩ = (⟨3515139359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2492,by decide⟩ = (⟨87880579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2492_0_0j0
  · exact n2492_0_0j1
  · exact n2492_0_0j2
  · exact n2492_0_0j3
  · exact n2492_0_0j4
  · exact n2492_0_0j5
  · exact n2492_0_0j6
  · exact n2492_0_0j7
  · exact n2492_0_0j8
  · exact n2492_0_0j9
  · exact n2492_0_0j10
private theorem n2493_0_0j0 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t0
private theorem n2493_0_0j1 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t1
private theorem n2493_0_0j2 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t2
private theorem n2493_0_0j3 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t3
private theorem n2493_0_0j5 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t5
private theorem n2493_0_0j6 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2493_0_0v (fun _ => activeSpan124) n2493_0_0t6
private theorem n2493_0_0j7 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t7
private theorem n2493_0_0j8 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t8
private theorem n2493_0_0j9 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2493_0_0v (by simp) n2493_0_0t9
private theorem n2493_0_0j4 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2493_valid endpointValue2494_valid endpointPass2493_4
private theorem n2493_0_0j10 : SpanFeatureComponent (atomOwner ⟨2493,by decide⟩) 124 (⟨87880579,141557760,by decide,by decide⟩ : ℚ) (⟨5207863,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2493_valid endpointValue2494_valid endpointPass2493_10
theorem atomReplay2493 : Numerics.SpanFeatureBounds (atomOwner ⟨2493,by decide⟩) (atomSpan ⟨2493,by decide⟩) (atomLeft ⟨2493,by decide⟩) (atomRight ⟨2493,by decide⟩) := by
  have hs : atomSpan ⟨2493,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2493,by decide⟩ = (⟨87880579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2493,by decide⟩ = (⟨5207863,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2493_0_0j0
  · exact n2493_0_0j1
  · exact n2493_0_0j2
  · exact n2493_0_0j3
  · exact n2493_0_0j4
  · exact n2493_0_0j5
  · exact n2493_0_0j6
  · exact n2493_0_0j7
  · exact n2493_0_0j8
  · exact n2493_0_0j9
  · exact n2493_0_0j10
private theorem n2494_0_0j0 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t0
private theorem n2494_0_0j1 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t1
private theorem n2494_0_0j2 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t2
private theorem n2494_0_0j3 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t3
private theorem n2494_0_0j5 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t5
private theorem n2494_0_0j6 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2494_0_0v (fun _ => activeSpan124) n2494_0_0t6
private theorem n2494_0_0j7 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t7
private theorem n2494_0_0j8 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t8
private theorem n2494_0_0j9 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2494_0_0v (by simp) n2494_0_0t9
private theorem n2494_0_0j4 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2494_valid endpointValue2495_valid endpointPass2494_4
private theorem n2494_0_0j10 : SpanFeatureComponent (atomOwner ⟨2494,by decide⟩) 124 (⟨5207863,8388608,by decide,by decide⟩ : ℚ) (⟨54928007,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2494_valid endpointValue2495_valid endpointPass2494_10
theorem atomReplay2494 : Numerics.SpanFeatureBounds (atomOwner ⟨2494,by decide⟩) (atomSpan ⟨2494,by decide⟩) (atomLeft ⟨2494,by decide⟩) (atomRight ⟨2494,by decide⟩) := by
  have hs : atomSpan ⟨2494,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2494,by decide⟩ = (⟨5207863,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2494,by decide⟩ = (⟨54928007,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2494_0_0j0
  · exact n2494_0_0j1
  · exact n2494_0_0j2
  · exact n2494_0_0j3
  · exact n2494_0_0j4
  · exact n2494_0_0j5
  · exact n2494_0_0j6
  · exact n2494_0_0j7
  · exact n2494_0_0j8
  · exact n2494_0_0j9
  · exact n2494_0_0j10
private theorem n2495_0_0j0 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t0
private theorem n2495_0_0j1 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t1
private theorem n2495_0_0j2 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t2
private theorem n2495_0_0j3 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t3
private theorem n2495_0_0j5 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t5
private theorem n2495_0_0j6 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2495_0_0v (fun _ => activeSpan124) n2495_0_0t6
private theorem n2495_0_0j7 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t7
private theorem n2495_0_0j8 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t8
private theorem n2495_0_0j9 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2495_0_0v (by simp) n2495_0_0t9
private theorem n2495_0_0j4 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2495_valid endpointValue2496_valid endpointPass2495_4
private theorem n2495_0_0j10 : SpanFeatureComponent (atomOwner ⟨2495,by decide⟩) 124 (⟨54928007,88473600,by decide,by decide⟩ : ℚ) (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2495_valid endpointValue2496_valid endpointPass2495_10
theorem atomReplay2495 : Numerics.SpanFeatureBounds (atomOwner ⟨2495,by decide⟩) (atomSpan ⟨2495,by decide⟩) (atomLeft ⟨2495,by decide⟩) (atomRight ⟨2495,by decide⟩) := by
  have hs : atomSpan ⟨2495,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2495,by decide⟩ = (⟨54928007,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2495,by decide⟩ = (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2495_0_0j0
  · exact n2495_0_0j1
  · exact n2495_0_0j2
  · exact n2495_0_0j3
  · exact n2495_0_0j4
  · exact n2495_0_0j5
  · exact n2495_0_0j6
  · exact n2495_0_0j7
  · exact n2495_0_0j8
  · exact n2495_0_0j9
  · exact n2495_0_0j10

theorem replayPart77 : CoversIndices AtomReplayed 2464 2496 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2464 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2464
  · intro h
    exact atomReplay2465
  · intro h
    exact atomReplay2466
  · intro h
    exact atomReplay2467
  · intro h
    exact atomReplay2468
  · intro h
    exact atomReplay2469
  · intro h
    exact atomReplay2470
  · intro h
    exact atomReplay2471
  · intro h
    exact atomReplay2472
  · intro h
    exact atomReplay2473
  · intro h
    exact atomReplay2474
  · intro h
    exact atomReplay2475
  · intro h
    exact atomReplay2476
  · intro h
    exact atomReplay2477
  · intro h
    exact atomReplay2478
  · intro h
    exact atomReplay2479
  · intro h
    exact atomReplay2480
  · intro h
    exact atomReplay2481
  · intro h
    exact atomReplay2482
  · intro h
    exact atomReplay2483
  · intro h
    exact atomReplay2484
  · intro h
    exact atomReplay2485
  · intro h
    exact atomReplay2486
  · intro h
    exact atomReplay2487
  · intro h
    exact atomReplay2488
  · intro h
    exact atomReplay2489
  · intro h
    exact atomReplay2490
  · intro h
    exact atomReplay2491
  · intro h
    exact atomReplay2492
  · intro h
    exact atomReplay2493
  · intro h
    exact atomReplay2494
  · intro h
    exact atomReplay2495
end Frankl.CertificateFeature
