import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part243
import Frankl.CertificateFeatureReplay.Part241
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7776_0_0j0 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t0
private theorem n7776_0_0j1 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t1
private theorem n7776_0_0j2 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t2
private theorem n7776_0_0j3 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t3
private theorem n7776_0_0j5 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t5
private theorem n7776_0_0j6 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7776_0_0v (fun _ => activeSpan132) n7776_0_0t6
private theorem n7776_0_0j7 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t7
private theorem n7776_0_0j8 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t8
private theorem n7776_0_0j9 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7776_0_0v (by simp) n7776_0_0t9
private theorem n7776_0_0j4 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7776_valid endpointValue7777_valid endpointPass7776_4
private theorem n7776_0_0j10 : SpanFeatureComponent (atomOwner ⟨7776,by decide⟩) 132 (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7776_valid endpointValue7777_valid endpointPass7776_10
theorem atomReplay7776 : Numerics.SpanFeatureBounds (atomOwner ⟨7776,by decide⟩) (atomSpan ⟨7776,by decide⟩) (atomLeft ⟨7776,by decide⟩) (atomRight ⟨7776,by decide⟩) := by
  have hs : atomSpan ⟨7776,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7776,by decide⟩ = (⟨1112797981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7776,by decide⟩ = (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7776_0_0j0
  · exact n7776_0_0j1
  · exact n7776_0_0j2
  · exact n7776_0_0j3
  · exact n7776_0_0j4
  · exact n7776_0_0j5
  · exact n7776_0_0j6
  · exact n7776_0_0j7
  · exact n7776_0_0j8
  · exact n7776_0_0j9
  · exact n7776_0_0j10
private theorem n7777_0_0j0 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t0
private theorem n7777_0_0j1 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t1
private theorem n7777_0_0j2 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t2
private theorem n7777_0_0j3 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t3
private theorem n7777_0_0j5 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t5
private theorem n7777_0_0j6 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7777_0_0v (fun _ => activeSpan132) n7777_0_0t6
private theorem n7777_0_0j7 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t7
private theorem n7777_0_0j8 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t8
private theorem n7777_0_0j9 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7777_0_0v (by simp) n7777_0_0t9
private theorem n7777_0_0j4 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7777_valid endpointValue7778_valid endpointPass7777_4
private theorem n7777_0_0j10 : SpanFeatureComponent (atomOwner ⟨7777,by decide⟩) 132 (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7777_valid endpointValue7778_valid endpointPass7777_10
theorem atomReplay7777 : Numerics.SpanFeatureBounds (atomOwner ⟨7777,by decide⟩) (atomSpan ⟨7777,by decide⟩) (atomLeft ⟨7777,by decide⟩) (atomRight ⟨7777,by decide⟩) := by
  have hs : atomSpan ⟨7777,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7777,by decide⟩ = (⟨3755745991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7777,by decide⟩ = (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7777_0_0j0
  · exact n7777_0_0j1
  · exact n7777_0_0j2
  · exact n7777_0_0j3
  · exact n7777_0_0j4
  · exact n7777_0_0j5
  · exact n7777_0_0j6
  · exact n7777_0_0j7
  · exact n7777_0_0j8
  · exact n7777_0_0j9
  · exact n7777_0_0j10
private theorem n7778_0_0j0 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t0
private theorem n7778_0_0j1 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t1
private theorem n7778_0_0j2 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t2
private theorem n7778_0_0j3 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t3
private theorem n7778_0_0j5 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t5
private theorem n7778_0_0j6 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7778_0_0v (fun _ => activeSpan132) n7778_0_0t6
private theorem n7778_0_0j7 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t7
private theorem n7778_0_0j8 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t8
private theorem n7778_0_0j9 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7778_0_0v (by simp) n7778_0_0t9
private theorem n7778_0_0j4 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7778_valid endpointValue7779_valid endpointPass7778_4
private theorem n7778_0_0j10 : SpanFeatureComponent (atomOwner ⟨7778,by decide⟩) 132 (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) (⟨17388201,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7778_valid endpointValue7779_valid endpointPass7778_10
theorem atomReplay7778 : Numerics.SpanFeatureBounds (atomOwner ⟨7778,by decide⟩) (atomSpan ⟨7778,by decide⟩) (atomLeft ⟨7778,by decide⟩) (atomRight ⟨7778,by decide⟩) := by
  have hs : atomSpan ⟨7778,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7778,by decide⟩ = (⟨30046389877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7778,by decide⟩ = (⟨17388201,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7778_0_0j0
  · exact n7778_0_0j1
  · exact n7778_0_0j2
  · exact n7778_0_0j3
  · exact n7778_0_0j4
  · exact n7778_0_0j5
  · exact n7778_0_0j6
  · exact n7778_0_0j7
  · exact n7778_0_0j8
  · exact n7778_0_0j9
  · exact n7778_0_0j10
private theorem n7779_0_0j0 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t0
private theorem n7779_0_0j1 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t1
private theorem n7779_0_0j2 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t2
private theorem n7779_0_0j3 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t3
private theorem n7779_0_0j5 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t5
private theorem n7779_0_0j6 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7779_0_0v (fun _ => activeSpan132) n7779_0_0t6
private theorem n7779_0_0j7 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t7
private theorem n7779_0_0j8 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t8
private theorem n7779_0_0j9 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7779_0_0v (by simp) n7779_0_0t9
private theorem n7779_0_0j4 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7779_valid endpointValue7780_valid endpointPass7779_4
private theorem n7779_0_0j10 : SpanFeatureComponent (atomOwner ⟨7779,by decide⟩) 132 (⟨17388201,26214400,by decide,by decide⟩ : ℚ) (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7779_valid endpointValue7780_valid endpointPass7779_10
theorem atomReplay7779 : Numerics.SpanFeatureBounds (atomOwner ⟨7779,by decide⟩) (atomSpan ⟨7779,by decide⟩) (atomLeft ⟨7779,by decide⟩) (atomRight ⟨7779,by decide⟩) := by
  have hs : atomSpan ⟨7779,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7779,by decide⟩ = (⟨17388201,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7779,by decide⟩ = (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7779_0_0j0
  · exact n7779_0_0j1
  · exact n7779_0_0j2
  · exact n7779_0_0j3
  · exact n7779_0_0j4
  · exact n7779_0_0j5
  · exact n7779_0_0j6
  · exact n7779_0_0j7
  · exact n7779_0_0j8
  · exact n7779_0_0j9
  · exact n7779_0_0j10
private theorem n7780_0_0j0 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t0
private theorem n7780_0_0j1 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t1
private theorem n7780_0_0j2 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t2
private theorem n7780_0_0j3 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t3
private theorem n7780_0_0j5 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t5
private theorem n7780_0_0j6 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7780_0_0v (fun _ => activeSpan132) n7780_0_0t6
private theorem n7780_0_0j7 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t7
private theorem n7780_0_0j8 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t8
private theorem n7780_0_0j9 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7780_0_0v (by simp) n7780_0_0t9
private theorem n7780_0_0j4 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7780_valid endpointValue7781_valid endpointPass7780_4
private theorem n7780_0_0j10 : SpanFeatureComponent (atomOwner ⟨7780,by decide⟩) 132 (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7780_valid endpointValue7781_valid endpointPass7780_10
theorem atomReplay7780 : Numerics.SpanFeatureBounds (atomOwner ⟨7780,by decide⟩) (atomSpan ⟨7780,by decide⟩) (atomLeft ⟨7780,by decide⟩) (atomRight ⟨7780,by decide⟩) := by
  have hs : atomSpan ⟨7780,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7780,by decide⟩ = (⟨1201889291,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7780,by decide⟩ = (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7780_0_0j0
  · exact n7780_0_0j1
  · exact n7780_0_0j2
  · exact n7780_0_0j3
  · exact n7780_0_0j4
  · exact n7780_0_0j5
  · exact n7780_0_0j6
  · exact n7780_0_0j7
  · exact n7780_0_0j8
  · exact n7780_0_0j9
  · exact n7780_0_0j10
private theorem n7781_0_0j0 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t0
private theorem n7781_0_0j1 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t1
private theorem n7781_0_0j2 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t2
private theorem n7781_0_0j3 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t3
private theorem n7781_0_0j5 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t5
private theorem n7781_0_0j6 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7781_0_0v (fun _ => activeSpan132) n7781_0_0t6
private theorem n7781_0_0j7 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t7
private theorem n7781_0_0j8 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t8
private theorem n7781_0_0j9 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7781_0_0v (by simp) n7781_0_0t9
private theorem n7781_0_0j4 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7781_valid endpointValue7782_valid endpointPass7781_4
private theorem n7781_0_0j10 : SpanFeatureComponent (atomOwner ⟨7781,by decide⟩) 132 (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7781_valid endpointValue7782_valid endpointPass7781_10
theorem atomReplay7781 : Numerics.SpanFeatureBounds (atomOwner ⟨7781,by decide⟩) (atomSpan ⟨7781,by decide⟩) (atomLeft ⟨7781,by decide⟩) (atomRight ⟨7781,by decide⟩) := by
  have hs : atomSpan ⟨7781,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7781,by decide⟩ = (⟨3755956589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7781,by decide⟩ = (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7781_0_0j0
  · exact n7781_0_0j1
  · exact n7781_0_0j2
  · exact n7781_0_0j3
  · exact n7781_0_0j4
  · exact n7781_0_0j5
  · exact n7781_0_0j6
  · exact n7781_0_0j7
  · exact n7781_0_0j8
  · exact n7781_0_0j9
  · exact n7781_0_0j10
private theorem n7782_0_0j0 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t0
private theorem n7782_0_0j1 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t1
private theorem n7782_0_0j2 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t2
private theorem n7782_0_0j3 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t3
private theorem n7782_0_0j5 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t5
private theorem n7782_0_0j6 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7782_0_0v (fun _ => activeSpan132) n7782_0_0t6
private theorem n7782_0_0j7 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t7
private theorem n7782_0_0j8 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t8
private theorem n7782_0_0j9 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7782_0_0v (by simp) n7782_0_0t9
private theorem n7782_0_0j4 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7782_valid endpointValue7783_valid endpointPass7782_4
private theorem n7782_0_0j10 : SpanFeatureComponent (atomOwner ⟨7782,by decide⟩) 132 (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) (⟨58688461,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7782_valid endpointValue7783_valid endpointPass7782_10
theorem atomReplay7782 : Numerics.SpanFeatureBounds (atomOwner ⟨7782,by decide⟩) (atomSpan ⟨7782,by decide⟩) (atomLeft ⟨7782,by decide⟩) (atomRight ⟨7782,by decide⟩) := by
  have hs : atomSpan ⟨7782,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7782,by decide⟩ = (⟨1112891579,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7782,by decide⟩ = (⟨58688461,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7782_0_0j0
  · exact n7782_0_0j1
  · exact n7782_0_0j2
  · exact n7782_0_0j3
  · exact n7782_0_0j4
  · exact n7782_0_0j5
  · exact n7782_0_0j6
  · exact n7782_0_0j7
  · exact n7782_0_0j8
  · exact n7782_0_0j9
  · exact n7782_0_0j10
private theorem n7783_0_0j0 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t0
private theorem n7783_0_0j1 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t1
private theorem n7783_0_0j2 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t2
private theorem n7783_0_0j3 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t3
private theorem n7783_0_0j5 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t5
private theorem n7783_0_0j6 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7783_0_0v (fun _ => activeSpan132) n7783_0_0t6
private theorem n7783_0_0j7 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t7
private theorem n7783_0_0j8 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t8
private theorem n7783_0_0j9 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7783_0_0v (by simp) n7783_0_0t9
private theorem n7783_0_0j4 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7783_valid endpointValue7784_valid endpointPass7783_4
private theorem n7783_0_0j10 : SpanFeatureComponent (atomOwner ⟨7783,by decide⟩) 132 (⟨58688461,88473600,by decide,by decide⟩ : ℚ) (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7783_valid endpointValue7784_valid endpointPass7783_10
theorem atomReplay7783 : Numerics.SpanFeatureBounds (atomOwner ⟨7783,by decide⟩) (atomSpan ⟨7783,by decide⟩) (atomLeft ⟨7783,by decide⟩) (atomRight ⟨7783,by decide⟩) := by
  have hs : atomSpan ⟨7783,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7783,by decide⟩ = (⟨58688461,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7783,by decide⟩ = (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7783_0_0j0
  · exact n7783_0_0j1
  · exact n7783_0_0j2
  · exact n7783_0_0j3
  · exact n7783_0_0j4
  · exact n7783_0_0j5
  · exact n7783_0_0j6
  · exact n7783_0_0j7
  · exact n7783_0_0j8
  · exact n7783_0_0j9
  · exact n7783_0_0j10
private theorem n7784_0_0j0 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t0
private theorem n7784_0_0j1 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t1
private theorem n7784_0_0j2 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t2
private theorem n7784_0_0j3 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t3
private theorem n7784_0_0j5 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t5
private theorem n7784_0_0j6 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7784_0_0v (fun _ => activeSpan132) n7784_0_0t6
private theorem n7784_0_0j7 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t7
private theorem n7784_0_0j8 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t8
private theorem n7784_0_0j9 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7784_0_0v (by simp) n7784_0_0t9
private theorem n7784_0_0j4 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7784_valid endpointValue7785_valid endpointPass7784_4
private theorem n7784_0_0j10 : SpanFeatureComponent (atomOwner ⟨7784,by decide⟩) 132 (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) (⟨27823453,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7784_valid endpointValue7785_valid endpointPass7784_10
theorem atomReplay7784 : Numerics.SpanFeatureBounds (atomOwner ⟨7784,by decide⟩) (atomSpan ⟨7784,by decide⟩) (atomLeft ⟨7784,by decide⟩) (atomRight ⟨7784,by decide⟩) := by
  have hs : atomSpan ⟨7784,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7784,by decide⟩ = (⟨30048910903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7784,by decide⟩ = (⟨27823453,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7784_0_0j0
  · exact n7784_0_0j1
  · exact n7784_0_0j2
  · exact n7784_0_0j3
  · exact n7784_0_0j4
  · exact n7784_0_0j5
  · exact n7784_0_0j6
  · exact n7784_0_0j7
  · exact n7784_0_0j8
  · exact n7784_0_0j9
  · exact n7784_0_0j10
private theorem n7785_0_0j0 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t0
private theorem n7785_0_0j1 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t1
private theorem n7785_0_0j2 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t2
private theorem n7785_0_0j3 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t3
private theorem n7785_0_0j5 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t5
private theorem n7785_0_0j6 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7785_0_0v (fun _ => activeSpan132) n7785_0_0t6
private theorem n7785_0_0j7 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t7
private theorem n7785_0_0j8 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t8
private theorem n7785_0_0j9 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7785_0_0v (by simp) n7785_0_0t9
private theorem n7785_0_0j4 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7785_valid endpointValue7786_valid endpointPass7785_4
private theorem n7785_0_0j10 : SpanFeatureComponent (atomOwner ⟨7785,by decide⟩) 132 (⟨27823453,41943040,by decide,by decide⟩ : ℚ) (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7785_valid endpointValue7786_valid endpointPass7785_10
theorem atomReplay7785 : Numerics.SpanFeatureBounds (atomOwner ⟨7785,by decide⟩) (atomSpan ⟨7785,by decide⟩) (atomLeft ⟨7785,by decide⟩) (atomRight ⟨7785,by decide⟩) := by
  have hs : atomSpan ⟨7785,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7785,by decide⟩ = (⟨27823453,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7785,by decide⟩ = (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7785_0_0j0
  · exact n7785_0_0j1
  · exact n7785_0_0j2
  · exact n7785_0_0j3
  · exact n7785_0_0j4
  · exact n7785_0_0j5
  · exact n7785_0_0j6
  · exact n7785_0_0j7
  · exact n7785_0_0j8
  · exact n7785_0_0j9
  · exact n7785_0_0j10
private theorem n7786_0_0j0 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t0
private theorem n7786_0_0j1 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t1
private theorem n7786_0_0j2 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t2
private theorem n7786_0_0j3 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t3
private theorem n7786_0_0j5 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t5
private theorem n7786_0_0j6 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7786_0_0v (fun _ => activeSpan132) n7786_0_0t6
private theorem n7786_0_0j7 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t7
private theorem n7786_0_0j8 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t8
private theorem n7786_0_0j9 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7786_0_0v (by simp) n7786_0_0t9
private theorem n7786_0_0j4 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7786_valid endpointValue7787_valid endpointPass7786_4
private theorem n7786_0_0j10 : SpanFeatureComponent (atomOwner ⟨7786,by decide⟩) 132 (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) (⟨469533817,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7786_valid endpointValue7787_valid endpointPass7786_10
theorem atomReplay7786 : Numerics.SpanFeatureBounds (atomOwner ⟨7786,by decide⟩) (atomSpan ⟨7786,by decide⟩) (atomLeft ⟨7786,by decide⟩) (atomRight ⟨7786,by decide⟩) := by
  have hs : atomSpan ⟨7786,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7786,by decide⟩ = (⟨30049747037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7786,by decide⟩ = (⟨469533817,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7786_0_0j0
  · exact n7786_0_0j1
  · exact n7786_0_0j2
  · exact n7786_0_0j3
  · exact n7786_0_0j4
  · exact n7786_0_0j5
  · exact n7786_0_0j6
  · exact n7786_0_0j7
  · exact n7786_0_0j8
  · exact n7786_0_0j9
  · exact n7786_0_0j10
private theorem n7787_0_0j0 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t0
private theorem n7787_0_0j1 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t1
private theorem n7787_0_0j2 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t2
private theorem n7787_0_0j3 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t3
private theorem n7787_0_0j5 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t5
private theorem n7787_0_0j6 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7787_0_0v (fun _ => activeSpan132) n7787_0_0t6
private theorem n7787_0_0j7 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t7
private theorem n7787_0_0j8 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t8
private theorem n7787_0_0j9 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7787_0_0v (by simp) n7787_0_0t9
private theorem n7787_0_0j4 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7787_valid endpointValue7788_valid endpointPass7787_4
private theorem n7787_0_0j10 : SpanFeatureComponent (atomOwner ⟨7787,by decide⟩) 132 (⟨469533817,707788800,by decide,by decide⟩ : ℚ) (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7787_valid endpointValue7788_valid endpointPass7787_10
theorem atomReplay7787 : Numerics.SpanFeatureBounds (atomOwner ⟨7787,by decide⟩) (atomSpan ⟨7787,by decide⟩) (atomLeft ⟨7787,by decide⟩) (atomRight ⟨7787,by decide⟩) := by
  have hs : atomSpan ⟨7787,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7787,by decide⟩ = (⟨469533817,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7787,by decide⟩ = (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7787_0_0j0
  · exact n7787_0_0j1
  · exact n7787_0_0j2
  · exact n7787_0_0j3
  · exact n7787_0_0j4
  · exact n7787_0_0j5
  · exact n7787_0_0j6
  · exact n7787_0_0j7
  · exact n7787_0_0j8
  · exact n7787_0_0j9
  · exact n7787_0_0j10
private theorem n7788_0_0j0 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t0
private theorem n7788_0_0j1 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t1
private theorem n7788_0_0j2 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t2
private theorem n7788_0_0j3 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t3
private theorem n7788_0_0j5 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t5
private theorem n7788_0_0j6 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7788_0_0v (fun _ => activeSpan132) n7788_0_0t6
private theorem n7788_0_0j7 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t7
private theorem n7788_0_0j8 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t8
private theorem n7788_0_0j9 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7788_0_0v (by simp) n7788_0_0t9
private theorem n7788_0_0j4 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7788_valid endpointValue7789_valid endpointPass7788_4
private theorem n7788_0_0j10 : SpanFeatureComponent (atomOwner ⟨7788,by decide⟩) 132 (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7788_valid endpointValue7789_valid endpointPass7788_10
theorem atomReplay7788 : Numerics.SpanFeatureBounds (atomOwner ⟨7788,by decide⟩) (atomSpan ⟨7788,by decide⟩) (atomLeft ⟨7788,by decide⟩) (atomRight ⟨7788,by decide⟩) := by
  have hs : atomSpan ⟨7788,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7788,by decide⟩ = (⟨1112984481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7788,by decide⟩ = (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7788_0_0j0
  · exact n7788_0_0j1
  · exact n7788_0_0j2
  · exact n7788_0_0j3
  · exact n7788_0_0j4
  · exact n7788_0_0j5
  · exact n7788_0_0j6
  · exact n7788_0_0j7
  · exact n7788_0_0j8
  · exact n7788_0_0j9
  · exact n7788_0_0j10
private theorem n7789_0_0j0 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t0
private theorem n7789_0_0j1 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t1
private theorem n7789_0_0j2 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t2
private theorem n7789_0_0j3 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t3
private theorem n7789_0_0j5 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t5
private theorem n7789_0_0j6 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7789_0_0v (fun _ => activeSpan132) n7789_0_0t6
private theorem n7789_0_0j7 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t7
private theorem n7789_0_0j8 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t8
private theorem n7789_0_0j9 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7789_0_0v (by simp) n7789_0_0t9
private theorem n7789_0_0j4 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7789_valid endpointValue7790_valid endpointPass7789_4
private theorem n7789_0_0j10 : SpanFeatureComponent (atomOwner ⟨7789,by decide⟩) 132 (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7789_valid endpointValue7790_valid endpointPass7789_10
theorem atomReplay7789 : Numerics.SpanFeatureBounds (atomOwner ⟨7789,by decide⟩) (atomSpan ⟨7789,by decide⟩) (atomLeft ⟨7789,by decide⟩) (atomRight ⟨7789,by decide⟩) := by
  have hs : atomSpan ⟨7789,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7789,by decide⟩ = (⟨3756374641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7789,by decide⟩ = (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7789_0_0j0
  · exact n7789_0_0j1
  · exact n7789_0_0j2
  · exact n7789_0_0j3
  · exact n7789_0_0j4
  · exact n7789_0_0j5
  · exact n7789_0_0j6
  · exact n7789_0_0j7
  · exact n7789_0_0j8
  · exact n7789_0_0j9
  · exact n7789_0_0j10
private theorem n7790_0_0j0 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t0
private theorem n7790_0_0j1 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t1
private theorem n7790_0_0j2 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t2
private theorem n7790_0_0j3 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t3
private theorem n7790_0_0j5 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t5
private theorem n7790_0_0j6 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7790_0_0v (fun _ => activeSpan132) n7790_0_0t6
private theorem n7790_0_0j7 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t7
private theorem n7790_0_0j8 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t8
private theorem n7790_0_0j9 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7790_0_0v (by simp) n7790_0_0t9
private theorem n7790_0_0j4 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7790_valid endpointValue7791_valid endpointPass7790_4
private theorem n7790_0_0j10 : SpanFeatureComponent (atomOwner ⟨7790,by decide⟩) 132 (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) (⟨33967,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7790_valid endpointValue7791_valid endpointPass7790_10
theorem atomReplay7790 : Numerics.SpanFeatureBounds (atomOwner ⟨7790,by decide⟩) (atomSpan ⟨7790,by decide⟩) (atomLeft ⟨7790,by decide⟩) (atomRight ⟨7790,by decide⟩) := by
  have hs : atomSpan ⟨7790,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7790,by decide⟩ = (⟨6010282541,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7790,by decide⟩ = (⟨33967,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7790_0_0j0
  · exact n7790_0_0j1
  · exact n7790_0_0j2
  · exact n7790_0_0j3
  · exact n7790_0_0j4
  · exact n7790_0_0j5
  · exact n7790_0_0j6
  · exact n7790_0_0j7
  · exact n7790_0_0j8
  · exact n7790_0_0j9
  · exact n7790_0_0j10
private theorem n7791_0_0j0 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t0
private theorem n7791_0_0j1 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t1
private theorem n7791_0_0j2 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t2
private theorem n7791_0_0j3 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t3
private theorem n7791_0_0j5 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t5
private theorem n7791_0_0j6 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7791_0_0v (fun _ => activeSpan132) n7791_0_0t6
private theorem n7791_0_0j7 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t7
private theorem n7791_0_0j8 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t8
private theorem n7791_0_0j9 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7791_0_0v (by simp) n7791_0_0t9
private theorem n7791_0_0j4 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7791_valid endpointValue7792_valid endpointPass7791_4
private theorem n7791_0_0j10 : SpanFeatureComponent (atomOwner ⟨7791,by decide⟩) 132 (⟨33967,51200,by decide,by decide⟩ : ℚ) (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7791_valid endpointValue7792_valid endpointPass7791_10
theorem atomReplay7791 : Numerics.SpanFeatureBounds (atomOwner ⟨7791,by decide⟩) (atomSpan ⟨7791,by decide⟩) (atomLeft ⟨7791,by decide⟩) (atomRight ⟨7791,by decide⟩) := by
  have hs : atomSpan ⟨7791,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7791,by decide⟩ = (⟨33967,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7791,by decide⟩ = (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7791_0_0j0
  · exact n7791_0_0j1
  · exact n7791_0_0j2
  · exact n7791_0_0j3
  · exact n7791_0_0j4
  · exact n7791_0_0j5
  · exact n7791_0_0j6
  · exact n7791_0_0j7
  · exact n7791_0_0j8
  · exact n7791_0_0j9
  · exact n7791_0_0j10
private theorem n7792_0_0j0 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t0
private theorem n7792_0_0j1 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t1
private theorem n7792_0_0j2 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t2
private theorem n7792_0_0j3 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t3
private theorem n7792_0_0j5 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t5
private theorem n7792_0_0j6 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7792_0_0v (fun _ => activeSpan132) n7792_0_0t6
private theorem n7792_0_0j7 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t7
private theorem n7792_0_0j8 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t8
private theorem n7792_0_0j9 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7792_0_0v (by simp) n7792_0_0t9
private theorem n7792_0_0j4 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7792_valid endpointValue7793_valid endpointPass7792_4
private theorem n7792_0_0j10 : SpanFeatureComponent (atomOwner ⟨7792,by decide⟩) 132 (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7792_valid endpointValue7793_valid endpointPass7792_10
theorem atomReplay7792 : Numerics.SpanFeatureBounds (atomOwner ⟨7792,by decide⟩) (atomSpan ⟨7792,by decide⟩) (atomLeft ⟨7792,by decide⟩) (atomRight ⟨7792,by decide⟩) := by
  have hs : atomSpan ⟨7792,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7792,by decide⟩ = (⟨30052242143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7792,by decide⟩ = (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7792_0_0j0
  · exact n7792_0_0j1
  · exact n7792_0_0j2
  · exact n7792_0_0j3
  · exact n7792_0_0j4
  · exact n7792_0_0j5
  · exact n7792_0_0j6
  · exact n7792_0_0j7
  · exact n7792_0_0j8
  · exact n7792_0_0j9
  · exact n7792_0_0j10
private theorem n7793_0_0j0 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t0
private theorem n7793_0_0j1 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t1
private theorem n7793_0_0j2 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t2
private theorem n7793_0_0j3 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t3
private theorem n7793_0_0j5 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t5
private theorem n7793_0_0j6 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7793_0_0v (fun _ => activeSpan132) n7793_0_0t6
private theorem n7793_0_0j7 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t7
private theorem n7793_0_0j8 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t8
private theorem n7793_0_0j9 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7793_0_0v (by simp) n7793_0_0t9
private theorem n7793_0_0j4 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7793_valid endpointValue7794_valid endpointPass7793_4
private theorem n7793_0_0j10 : SpanFeatureComponent (atomOwner ⟨7793,by decide⟩) 132 (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7793_valid endpointValue7794_valid endpointPass7793_10
theorem atomReplay7793 : Numerics.SpanFeatureBounds (atomOwner ⟨7793,by decide⟩) (atomSpan ⟨7793,by decide⟩) (atomLeft ⟨7793,by decide⟩) (atomRight ⟨7793,by decide⟩) := by
  have hs : atomSpan ⟨7793,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7793,by decide⟩ = (⟨3756581999,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7793,by decide⟩ = (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7793_0_0j0
  · exact n7793_0_0j1
  · exact n7793_0_0j2
  · exact n7793_0_0j3
  · exact n7793_0_0j4
  · exact n7793_0_0j5
  · exact n7793_0_0j6
  · exact n7793_0_0j7
  · exact n7793_0_0j8
  · exact n7793_0_0j9
  · exact n7793_0_0j10
private theorem n7794_0_0j0 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t0
private theorem n7794_0_0j1 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t1
private theorem n7794_0_0j2 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t2
private theorem n7794_0_0j3 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t3
private theorem n7794_0_0j5 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t5
private theorem n7794_0_0j6 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7794_0_0v (fun _ => activeSpan132) n7794_0_0t6
private theorem n7794_0_0j7 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t7
private theorem n7794_0_0j8 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t8
private theorem n7794_0_0j9 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7794_0_0v (by simp) n7794_0_0t9
private theorem n7794_0_0j4 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7794_valid endpointValue7795_valid endpointPass7794_4
private theorem n7794_0_0j10 : SpanFeatureComponent (atomOwner ⟨7794,by decide⟩) 132 (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) (⟨93917131,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7794_valid endpointValue7795_valid endpointPass7794_10
theorem atomReplay7794 : Numerics.SpanFeatureBounds (atomOwner ⟨7794,by decide⟩) (atomSpan ⟨7794,by decide⟩) (atomLeft ⟨7794,by decide⟩) (atomRight ⟨7794,by decide⟩) := by
  have hs : atomSpan ⟨7794,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7794,by decide⟩ = (⟨1113076639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7794,by decide⟩ = (⟨93917131,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7794_0_0j0
  · exact n7794_0_0j1
  · exact n7794_0_0j2
  · exact n7794_0_0j3
  · exact n7794_0_0j4
  · exact n7794_0_0j5
  · exact n7794_0_0j6
  · exact n7794_0_0j7
  · exact n7794_0_0j8
  · exact n7794_0_0j9
  · exact n7794_0_0j10
private theorem n7795_0_0j0 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t0
private theorem n7795_0_0j1 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t1
private theorem n7795_0_0j2 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t2
private theorem n7795_0_0j3 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t3
private theorem n7795_0_0j5 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t5
private theorem n7795_0_0j6 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7795_0_0v (fun _ => activeSpan132) n7795_0_0t6
private theorem n7795_0_0j7 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t7
private theorem n7795_0_0j8 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t8
private theorem n7795_0_0j9 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7795_0_0v (by simp) n7795_0_0t9
private theorem n7795_0_0j4 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7795_valid endpointValue7796_valid endpointPass7795_4
private theorem n7795_0_0j10 : SpanFeatureComponent (atomOwner ⟨7795,by decide⟩) 132 (⟨93917131,141557760,by decide,by decide⟩ : ℚ) (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7795_valid endpointValue7796_valid endpointPass7795_10
theorem atomReplay7795 : Numerics.SpanFeatureBounds (atomOwner ⟨7795,by decide⟩) (atomSpan ⟨7795,by decide⟩) (atomLeft ⟨7795,by decide⟩) (atomRight ⟨7795,by decide⟩) := by
  have hs : atomSpan ⟨7795,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7795,by decide⟩ = (⟨93917131,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7795,by decide⟩ = (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7795_0_0j0
  · exact n7795_0_0j1
  · exact n7795_0_0j2
  · exact n7795_0_0j3
  · exact n7795_0_0j4
  · exact n7795_0_0j5
  · exact n7795_0_0j6
  · exact n7795_0_0j7
  · exact n7795_0_0j8
  · exact n7795_0_0j9
  · exact n7795_0_0j10
private theorem n7796_0_0j0 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t0
private theorem n7796_0_0j1 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t1
private theorem n7796_0_0j2 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t2
private theorem n7796_0_0j3 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t3
private theorem n7796_0_0j5 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t5
private theorem n7796_0_0j6 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7796_0_0v (fun _ => activeSpan132) n7796_0_0t6
private theorem n7796_0_0j7 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t7
private theorem n7796_0_0j8 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t8
private theorem n7796_0_0j9 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7796_0_0v (by simp) n7796_0_0t9
private theorem n7796_0_0j4 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7796_valid endpointValue7797_valid endpointPass7796_4
private theorem n7796_0_0j10 : SpanFeatureComponent (atomOwner ⟨7796,by decide⟩) 132 (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) (⟨139140303,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7796_valid endpointValue7797_valid endpointPass7796_10
theorem atomReplay7796 : Numerics.SpanFeatureBounds (atomOwner ⟨7796,by decide⟩) (atomSpan ⟨7796,by decide⟩) (atomLeft ⟨7796,by decide⟩) (atomRight ⟨7796,by decide⟩) := by
  have hs : atomSpan ⟨7796,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7796,by decide⟩ = (⟨30053893987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7796,by decide⟩ = (⟨139140303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7796_0_0j0
  · exact n7796_0_0j1
  · exact n7796_0_0j2
  · exact n7796_0_0j3
  · exact n7796_0_0j4
  · exact n7796_0_0j5
  · exact n7796_0_0j6
  · exact n7796_0_0j7
  · exact n7796_0_0j8
  · exact n7796_0_0j9
  · exact n7796_0_0j10
private theorem n7797_0_0j0 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t0
private theorem n7797_0_0j1 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t1
private theorem n7797_0_0j2 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t2
private theorem n7797_0_0j3 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t3
private theorem n7797_0_0j5 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t5
private theorem n7797_0_0j6 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7797_0_0v (fun _ => activeSpan132) n7797_0_0t6
private theorem n7797_0_0j7 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t7
private theorem n7797_0_0j8 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t8
private theorem n7797_0_0j9 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7797_0_0v (by simp) n7797_0_0t9
private theorem n7797_0_0j4 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7797_valid endpointValue7798_valid endpointPass7797_4
private theorem n7797_0_0j10 : SpanFeatureComponent (atomOwner ⟨7797,by decide⟩) 132 (⟨139140303,209715200,by decide,by decide⟩ : ℚ) (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7797_valid endpointValue7798_valid endpointPass7797_10
theorem atomReplay7797 : Numerics.SpanFeatureBounds (atomOwner ⟨7797,by decide⟩) (atomSpan ⟨7797,by decide⟩) (atomLeft ⟨7797,by decide⟩) (atomRight ⟨7797,by decide⟩) := by
  have hs : atomSpan ⟨7797,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7797,by decide⟩ = (⟨139140303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7797,by decide⟩ = (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7797_0_0j0
  · exact n7797_0_0j1
  · exact n7797_0_0j2
  · exact n7797_0_0j3
  · exact n7797_0_0j4
  · exact n7797_0_0j5
  · exact n7797_0_0j6
  · exact n7797_0_0j7
  · exact n7797_0_0j8
  · exact n7797_0_0j9
  · exact n7797_0_0j10
private theorem n7798_0_0j0 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t0
private theorem n7798_0_0j1 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t1
private theorem n7798_0_0j2 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t2
private theorem n7798_0_0j3 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t3
private theorem n7798_0_0j5 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t5
private theorem n7798_0_0j6 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7798_0_0v (fun _ => activeSpan132) n7798_0_0t6
private theorem n7798_0_0j7 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t7
private theorem n7798_0_0j8 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t8
private theorem n7798_0_0j9 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7798_0_0v (by simp) n7798_0_0t9
private theorem n7798_0_0j4 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7798_valid endpointValue7799_valid endpointPass7798_4
private theorem n7798_0_0j10 : SpanFeatureComponent (atomOwner ⟨7798,by decide⟩) 132 (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) (⟨58701419,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7798_valid endpointValue7799_valid endpointPass7798_10
theorem atomReplay7798 : Numerics.SpanFeatureBounds (atomOwner ⟨7798,by decide⟩) (atomSpan ⟨7798,by decide⟩) (atomLeft ⟨7798,by decide⟩) (atomRight ⟨7798,by decide⟩) := by
  have hs : atomSpan ⟨7798,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7798,by decide⟩ = (⟨30054716297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7798,by decide⟩ = (⟨58701419,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7798_0_0j0
  · exact n7798_0_0j1
  · exact n7798_0_0j2
  · exact n7798_0_0j3
  · exact n7798_0_0j4
  · exact n7798_0_0j5
  · exact n7798_0_0j6
  · exact n7798_0_0j7
  · exact n7798_0_0j8
  · exact n7798_0_0j9
  · exact n7798_0_0j10
private theorem n7799_0_0j0 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t0
private theorem n7799_0_0j1 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t1
private theorem n7799_0_0j2 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t2
private theorem n7799_0_0j3 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t3
private theorem n7799_0_0j5 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t5
private theorem n7799_0_0j6 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7799_0_0v (fun _ => activeSpan132) n7799_0_0t6
private theorem n7799_0_0j7 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t7
private theorem n7799_0_0j8 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t8
private theorem n7799_0_0j9 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7799_0_0v (by simp) n7799_0_0t9
private theorem n7799_0_0j4 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7799_valid endpointValue7800_valid endpointPass7799_4
private theorem n7799_0_0j10 : SpanFeatureComponent (atomOwner ⟨7799,by decide⟩) 132 (⟨58701419,88473600,by decide,by decide⟩ : ℚ) (⟨222633601,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7799_valid endpointValue7800_valid endpointPass7799_10
theorem atomReplay7799 : Numerics.SpanFeatureBounds (atomOwner ⟨7799,by decide⟩) (atomSpan ⟨7799,by decide⟩) (atomLeft ⟨7799,by decide⟩) (atomRight ⟨7799,by decide⟩) := by
  have hs : atomSpan ⟨7799,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7799,by decide⟩ = (⟨58701419,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7799,by decide⟩ = (⟨222633601,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7799_0_0j0
  · exact n7799_0_0j1
  · exact n7799_0_0j2
  · exact n7799_0_0j3
  · exact n7799_0_0j4
  · exact n7799_0_0j5
  · exact n7799_0_0j6
  · exact n7799_0_0j7
  · exact n7799_0_0j8
  · exact n7799_0_0j9
  · exact n7799_0_0j10
private theorem n7800_0_0j0 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t0
private theorem n7800_0_0j1 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t1
private theorem n7800_0_0j2 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t2
private theorem n7800_0_0j3 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t3
private theorem n7800_0_0j5 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t5
private theorem n7800_0_0j6 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7800_0_0v (fun _ => activeSpan132) n7800_0_0t6
private theorem n7800_0_0j7 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t7
private theorem n7800_0_0j8 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t8
private theorem n7800_0_0j9 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7800_0_0v (by simp) n7800_0_0t9
private theorem n7800_0_0j4 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7800_valid endpointValue7801_valid endpointPass7800_4
private theorem n7800_0_0j10 : SpanFeatureComponent (atomOwner ⟨7800,by decide⟩) 132 (⟨222633601,335544320,by decide,by decide⟩ : ℚ) (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7800_valid endpointValue7801_valid endpointPass7800_10
theorem atomReplay7800 : Numerics.SpanFeatureBounds (atomOwner ⟨7800,by decide⟩) (atomSpan ⟨7800,by decide⟩) (atomLeft ⟨7800,by decide⟩) (atomRight ⟨7800,by decide⟩) := by
  have hs : atomSpan ⟨7800,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7800,by decide⟩ = (⟨222633601,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7800,by decide⟩ = (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7800_0_0j0
  · exact n7800_0_0j1
  · exact n7800_0_0j2
  · exact n7800_0_0j3
  · exact n7800_0_0j4
  · exact n7800_0_0j5
  · exact n7800_0_0j6
  · exact n7800_0_0j7
  · exact n7800_0_0j8
  · exact n7800_0_0j9
  · exact n7800_0_0j10
private theorem n7801_0_0j0 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t0
private theorem n7801_0_0j1 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t1
private theorem n7801_0_0j2 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t2
private theorem n7801_0_0j3 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t3
private theorem n7801_0_0j5 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t5
private theorem n7801_0_0j6 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7801_0_0v (fun _ => activeSpan132) n7801_0_0t6
private theorem n7801_0_0j7 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t7
private theorem n7801_0_0j8 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t8
private theorem n7801_0_0j9 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7801_0_0v (by simp) n7801_0_0t9
private theorem n7801_0_0j4 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7801_valid endpointValue7802_valid endpointPass7801_4
private theorem n7801_0_0j10 : SpanFeatureComponent (atomOwner ⟨7801,by decide⟩) 132 (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7801_valid endpointValue7802_valid endpointPass7801_10
theorem atomReplay7801 : Numerics.SpanFeatureBounds (atomOwner ⟨7801,by decide⟩) (atomSpan ⟨7801,by decide⟩) (atomLeft ⟨7801,by decide⟩) (atomRight ⟨7801,by decide⟩) := by
  have hs : atomSpan ⟨7801,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7801,by decide⟩ = (⟨3756993139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7801,by decide⟩ = (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7801_0_0j0
  · exact n7801_0_0j1
  · exact n7801_0_0j2
  · exact n7801_0_0j3
  · exact n7801_0_0j4
  · exact n7801_0_0j5
  · exact n7801_0_0j6
  · exact n7801_0_0j7
  · exact n7801_0_0j8
  · exact n7801_0_0j9
  · exact n7801_0_0j10
private theorem n7802_0_0j0 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t0
private theorem n7802_0_0j1 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t1
private theorem n7802_0_0j2 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t2
private theorem n7802_0_0j3 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t3
private theorem n7802_0_0j5 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t5
private theorem n7802_0_0j6 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7802_0_0v (fun _ => activeSpan132) n7802_0_0t6
private theorem n7802_0_0j7 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t7
private theorem n7802_0_0j8 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t8
private theorem n7802_0_0j9 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7802_0_0v (by simp) n7802_0_0t9
private theorem n7802_0_0j4 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7802_valid endpointValue7803_valid endpointPass7802_4
private theorem n7802_0_0j10 : SpanFeatureComponent (atomOwner ⟨7802,by decide⟩) 132 (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) (⟨17393959,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7802_valid endpointValue7803_valid endpointPass7802_10
theorem atomReplay7802 : Numerics.SpanFeatureBounds (atomOwner ⟨7802,by decide⟩) (atomSpan ⟨7802,by decide⟩) (atomLeft ⟨7802,by decide⟩) (atomRight ⟨7802,by decide⟩) := by
  have hs : atomSpan ⟨7802,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7802,by decide⟩ = (⟨30056353453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7802,by decide⟩ = (⟨17393959,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7802_0_0j0
  · exact n7802_0_0j1
  · exact n7802_0_0j2
  · exact n7802_0_0j3
  · exact n7802_0_0j4
  · exact n7802_0_0j5
  · exact n7802_0_0j6
  · exact n7802_0_0j7
  · exact n7802_0_0j8
  · exact n7802_0_0j9
  · exact n7802_0_0j10
private theorem n7803_0_0j0 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t0
private theorem n7803_0_0j1 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t1
private theorem n7803_0_0j2 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t2
private theorem n7803_0_0j3 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t3
private theorem n7803_0_0j5 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t5
private theorem n7803_0_0j6 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7803_0_0v (fun _ => activeSpan132) n7803_0_0t6
private theorem n7803_0_0j7 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t7
private theorem n7803_0_0j8 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t8
private theorem n7803_0_0j9 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7803_0_0v (by simp) n7803_0_0t9
private theorem n7803_0_0j4 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7803_valid endpointValue7804_valid endpointPass7803_4
private theorem n7803_0_0j10 : SpanFeatureComponent (atomOwner ⟨7803,by decide⟩) 132 (⟨17393959,26214400,by decide,by decide⟩ : ℚ) (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7803_valid endpointValue7804_valid endpointPass7803_10
theorem atomReplay7803 : Numerics.SpanFeatureBounds (atomOwner ⟨7803,by decide⟩) (atomSpan ⟨7803,by decide⟩) (atomLeft ⟨7803,by decide⟩) (atomRight ⟨7803,by decide⟩) := by
  have hs : atomSpan ⟨7803,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7803,by decide⟩ = (⟨17393959,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7803,by decide⟩ = (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7803_0_0j0
  · exact n7803_0_0j1
  · exact n7803_0_0j2
  · exact n7803_0_0j3
  · exact n7803_0_0j4
  · exact n7803_0_0j5
  · exact n7803_0_0j6
  · exact n7803_0_0j7
  · exact n7803_0_0j8
  · exact n7803_0_0j9
  · exact n7803_0_0j10
private theorem n7804_0_0j0 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t0
private theorem n7804_0_0j1 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t1
private theorem n7804_0_0j2 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t2
private theorem n7804_0_0j3 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t3
private theorem n7804_0_0j5 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t5
private theorem n7804_0_0j6 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7804_0_0v (fun _ => activeSpan132) n7804_0_0t6
private theorem n7804_0_0j7 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t7
private theorem n7804_0_0j8 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t8
private theorem n7804_0_0j9 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7804_0_0v (by simp) n7804_0_0t9
private theorem n7804_0_0j4 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7804_valid endpointValue7805_valid endpointPass7804_4
private theorem n7804_0_0j10 : SpanFeatureComponent (atomOwner ⟨7804,by decide⟩) 132 (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) (⟨150287873,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7804_valid endpointValue7805_valid endpointPass7804_10
theorem atomReplay7804 : Numerics.SpanFeatureBounds (atomOwner ⟨7804,by decide⟩) (atomSpan ⟨7804,by decide⟩) (atomLeft ⟨7804,by decide⟩) (atomRight ⟨7804,by decide⟩) := by
  have hs : atomSpan ⟨7804,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7804,by decide⟩ = (⟨30057168203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7804,by decide⟩ = (⟨150287873,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7804_0_0j0
  · exact n7804_0_0j1
  · exact n7804_0_0j2
  · exact n7804_0_0j3
  · exact n7804_0_0j4
  · exact n7804_0_0j5
  · exact n7804_0_0j6
  · exact n7804_0_0j7
  · exact n7804_0_0j8
  · exact n7804_0_0j9
  · exact n7804_0_0j10
private theorem n7805_0_0j0 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t0
private theorem n7805_0_0j1 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t1
private theorem n7805_0_0j2 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t2
private theorem n7805_0_0j3 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t3
private theorem n7805_0_0j5 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t5
private theorem n7805_0_0j6 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7805_0_0v (fun _ => activeSpan132) n7805_0_0t6
private theorem n7805_0_0j7 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t7
private theorem n7805_0_0j8 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t8
private theorem n7805_0_0j9 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7805_0_0v (by simp) n7805_0_0t9
private theorem n7805_0_0j4 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7805_valid endpointValue7806_valid endpointPass7805_4
private theorem n7805_0_0j10 : SpanFeatureComponent (atomOwner ⟨7805,by decide⟩) 132 (⟨150287873,226492416,by decide,by decide⟩ : ℚ) (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7805_valid endpointValue7806_valid endpointPass7805_10
theorem atomReplay7805 : Numerics.SpanFeatureBounds (atomOwner ⟨7805,by decide⟩) (atomSpan ⟨7805,by decide⟩) (atomLeft ⟨7805,by decide⟩) (atomRight ⟨7805,by decide⟩) := by
  have hs : atomSpan ⟨7805,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7805,by decide⟩ = (⟨150287873,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7805,by decide⟩ = (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7805_0_0j0
  · exact n7805_0_0j1
  · exact n7805_0_0j2
  · exact n7805_0_0j3
  · exact n7805_0_0j4
  · exact n7805_0_0j5
  · exact n7805_0_0j6
  · exact n7805_0_0j7
  · exact n7805_0_0j8
  · exact n7805_0_0j9
  · exact n7805_0_0j10
private theorem n7806_0_0j0 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t0
private theorem n7806_0_0j1 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t1
private theorem n7806_0_0j2 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t2
private theorem n7806_0_0j3 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t3
private theorem n7806_0_0j5 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t5
private theorem n7806_0_0j6 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7806_0_0v (fun _ => activeSpan132) n7806_0_0t6
private theorem n7806_0_0j7 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t7
private theorem n7806_0_0j8 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t8
private theorem n7806_0_0j9 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7806_0_0v (by simp) n7806_0_0t9
private theorem n7806_0_0j4 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7806_valid endpointValue7807_valid endpointPass7806_4
private theorem n7806_0_0j10 : SpanFeatureComponent (atomOwner ⟨7806,by decide⟩) 132 (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) (⟨7338473,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7806_valid endpointValue7807_valid endpointPass7806_10
theorem atomReplay7806 : Numerics.SpanFeatureBounds (atomOwner ⟨7806,by decide⟩) (atomSpan ⟨7806,by decide⟩) (atomLeft ⟨7806,by decide⟩) (atomRight ⟨7806,by decide⟩) := by
  have hs : atomSpan ⟨7806,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7806,by decide⟩ = (⟨1113258531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7806,by decide⟩ = (⟨7338473,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7806_0_0j0
  · exact n7806_0_0j1
  · exact n7806_0_0j2
  · exact n7806_0_0j3
  · exact n7806_0_0j4
  · exact n7806_0_0j5
  · exact n7806_0_0j6
  · exact n7806_0_0j7
  · exact n7806_0_0j8
  · exact n7806_0_0j9
  · exact n7806_0_0j10
private theorem n7807_0_0j0 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t0
private theorem n7807_0_0j1 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t1
private theorem n7807_0_0j2 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t2
private theorem n7807_0_0j3 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t3
private theorem n7807_0_0j5 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t5
private theorem n7807_0_0j6 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7807_0_0v (fun _ => activeSpan132) n7807_0_0t6
private theorem n7807_0_0j7 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t7
private theorem n7807_0_0j8 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t8
private theorem n7807_0_0j9 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7807_0_0v (by simp) n7807_0_0t9
private theorem n7807_0_0j4 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7807_valid endpointValue7808_valid endpointPass7807_4
private theorem n7807_0_0j10 : SpanFeatureComponent (atomOwner ⟨7807,by decide⟩) 132 (⟨7338473,11059200,by decide,by decide⟩ : ℚ) (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7807_valid endpointValue7808_valid endpointPass7807_10
theorem atomReplay7807 : Numerics.SpanFeatureBounds (atomOwner ⟨7807,by decide⟩) (atomSpan ⟨7807,by decide⟩) (atomLeft ⟨7807,by decide⟩) (atomRight ⟨7807,by decide⟩) := by
  have hs : atomSpan ⟨7807,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7807,by decide⟩ = (⟨7338473,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7807,by decide⟩ = (⟨30058789807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7807_0_0j0
  · exact n7807_0_0j1
  · exact n7807_0_0j2
  · exact n7807_0_0j3
  · exact n7807_0_0j4
  · exact n7807_0_0j5
  · exact n7807_0_0j6
  · exact n7807_0_0j7
  · exact n7807_0_0j8
  · exact n7807_0_0j9
  · exact n7807_0_0j10

theorem replayPart243 : CoversIndices AtomReplayed 7776 7808 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7776 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7776
  · intro h
    exact atomReplay7777
  · intro h
    exact atomReplay7778
  · intro h
    exact atomReplay7779
  · intro h
    exact atomReplay7780
  · intro h
    exact atomReplay7781
  · intro h
    exact atomReplay7782
  · intro h
    exact atomReplay7783
  · intro h
    exact atomReplay7784
  · intro h
    exact atomReplay7785
  · intro h
    exact atomReplay7786
  · intro h
    exact atomReplay7787
  · intro h
    exact atomReplay7788
  · intro h
    exact atomReplay7789
  · intro h
    exact atomReplay7790
  · intro h
    exact atomReplay7791
  · intro h
    exact atomReplay7792
  · intro h
    exact atomReplay7793
  · intro h
    exact atomReplay7794
  · intro h
    exact atomReplay7795
  · intro h
    exact atomReplay7796
  · intro h
    exact atomReplay7797
  · intro h
    exact atomReplay7798
  · intro h
    exact atomReplay7799
  · intro h
    exact atomReplay7800
  · intro h
    exact atomReplay7801
  · intro h
    exact atomReplay7802
  · intro h
    exact atomReplay7803
  · intro h
    exact atomReplay7804
  · intro h
    exact atomReplay7805
  · intro h
    exact atomReplay7806
  · intro h
    exact atomReplay7807
end Frankl.CertificateFeature
