import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part134
import Frankl.CertificateFeatureReplay.Part132
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4288_0_0j0 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t0
private theorem n4288_0_0j1 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t1
private theorem n4288_0_0j2 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t2
private theorem n4288_0_0j3 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t3
private theorem n4288_0_0j5 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t5
private theorem n4288_0_0j6 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4288_0_0v (fun _ => activeSpan127) n4288_0_0t6
private theorem n4288_0_0j7 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t7
private theorem n4288_0_0j8 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t8
private theorem n4288_0_0j9 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4288_0_0v (by simp) n4288_0_0t9
private theorem n4288_0_0j4 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4288_valid endpointValue4289_valid endpointPass4288_4
private theorem n4288_0_0j10 : SpanFeatureComponent (atomOwner ⟨4288,by decide⟩) 127 (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4288_valid endpointValue4289_valid endpointPass4288_10
theorem atomReplay4288 : Numerics.SpanFeatureBounds (atomOwner ⟨4288,by decide⟩) (atomSpan ⟨4288,by decide⟩) (atomLeft ⟨4288,by decide⟩) (atomRight ⟨4288,by decide⟩) := by
  have hs : atomSpan ⟨4288,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4288,by decide⟩ = (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4288,by decide⟩ = (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4288_0_0j0
  · exact n4288_0_0j1
  · exact n4288_0_0j2
  · exact n4288_0_0j3
  · exact n4288_0_0j4
  · exact n4288_0_0j5
  · exact n4288_0_0j6
  · exact n4288_0_0j7
  · exact n4288_0_0j8
  · exact n4288_0_0j9
  · exact n4288_0_0j10
private theorem n4289_0_0j0 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t0
private theorem n4289_0_0j1 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t1
private theorem n4289_0_0j2 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t2
private theorem n4289_0_0j3 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t3
private theorem n4289_0_0j5 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t5
private theorem n4289_0_0j6 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4289_0_0v (fun _ => activeSpan127) n4289_0_0t6
private theorem n4289_0_0j7 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t7
private theorem n4289_0_0j8 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t8
private theorem n4289_0_0j9 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4289_0_0v (by simp) n4289_0_0t9
private theorem n4289_0_0j4 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4289_valid endpointValue4290_valid endpointPass4289_4
private theorem n4289_0_0j10 : SpanFeatureComponent (atomOwner ⟨4289,by decide⟩) 127 (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) (⟨32523,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4289_valid endpointValue4290_valid endpointPass4289_10
theorem atomReplay4289 : Numerics.SpanFeatureBounds (atomOwner ⟨4289,by decide⟩) (atomSpan ⟨4289,by decide⟩) (atomLeft ⟨4289,by decide⟩) (atomRight ⟨4289,by decide⟩) := by
  have hs : atomSpan ⟨4289,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4289,by decide⟩ = (⟨28774076257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4289,by decide⟩ = (⟨32523,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4289_0_0j0
  · exact n4289_0_0j1
  · exact n4289_0_0j2
  · exact n4289_0_0j3
  · exact n4289_0_0j4
  · exact n4289_0_0j5
  · exact n4289_0_0j6
  · exact n4289_0_0j7
  · exact n4289_0_0j8
  · exact n4289_0_0j9
  · exact n4289_0_0j10
private theorem n4290_0_0j0 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t0
private theorem n4290_0_0j1 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t1
private theorem n4290_0_0j2 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t2
private theorem n4290_0_0j3 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t3
private theorem n4290_0_0j5 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t5
private theorem n4290_0_0j6 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4290_0_0v (fun _ => activeSpan127) n4290_0_0t6
private theorem n4290_0_0j7 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t7
private theorem n4290_0_0j8 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t8
private theorem n4290_0_0j9 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4290_0_0v (by simp) n4290_0_0t9
private theorem n4290_0_0j4 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4290_valid endpointValue4291_valid endpointPass4290_4
private theorem n4290_0_0j10 : SpanFeatureComponent (atomOwner ⟨4290,by decide⟩) 127 (⟨32523,51200,by decide,by decide⟩ : ℚ) (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4290_valid endpointValue4291_valid endpointPass4290_10
theorem atomReplay4290 : Numerics.SpanFeatureBounds (atomOwner ⟨4290,by decide⟩) (atomSpan ⟨4290,by decide⟩) (atomLeft ⟨4290,by decide⟩) (atomRight ⟨4290,by decide⟩) := by
  have hs : atomSpan ⟨4290,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4290,by decide⟩ = (⟨32523,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4290,by decide⟩ = (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4290_0_0j0
  · exact n4290_0_0j1
  · exact n4290_0_0j2
  · exact n4290_0_0j3
  · exact n4290_0_0j4
  · exact n4290_0_0j5
  · exact n4290_0_0j6
  · exact n4290_0_0j7
  · exact n4290_0_0j8
  · exact n4290_0_0j9
  · exact n4290_0_0j10
private theorem n4291_0_0j0 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t0
private theorem n4291_0_0j1 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t1
private theorem n4291_0_0j2 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t2
private theorem n4291_0_0j3 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t3
private theorem n4291_0_0j5 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t5
private theorem n4291_0_0j6 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4291_0_0v (fun _ => activeSpan127) n4291_0_0t6
private theorem n4291_0_0j7 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t7
private theorem n4291_0_0j8 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t8
private theorem n4291_0_0j9 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4291_0_0v (by simp) n4291_0_0t9
private theorem n4291_0_0j4 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4291_valid endpointValue4292_valid endpointPass4291_4
private theorem n4291_0_0j10 : SpanFeatureComponent (atomOwner ⟨4291,by decide⟩) 127 (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4291_valid endpointValue4292_valid endpointPass4291_10
theorem atomReplay4291 : Numerics.SpanFeatureBounds (atomOwner ⟨4291,by decide⟩) (atomSpan ⟨4291,by decide⟩) (atomLeft ⟨4291,by decide⟩) (atomRight ⟨4291,by decide⟩) := by
  have hs : atomSpan ⟨4291,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4291,by decide⟩ = (⟨28774463327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4291,by decide⟩ = (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4291_0_0j0
  · exact n4291_0_0j1
  · exact n4291_0_0j2
  · exact n4291_0_0j3
  · exact n4291_0_0j4
  · exact n4291_0_0j5
  · exact n4291_0_0j6
  · exact n4291_0_0j7
  · exact n4291_0_0j8
  · exact n4291_0_0j9
  · exact n4291_0_0j10
private theorem n4292_0_0j0 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t0
private theorem n4292_0_0j1 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t1
private theorem n4292_0_0j2 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t2
private theorem n4292_0_0j3 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t3
private theorem n4292_0_0j5 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t5
private theorem n4292_0_0j6 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4292_0_0v (fun _ => activeSpan127) n4292_0_0t6
private theorem n4292_0_0j7 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t7
private theorem n4292_0_0j8 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t8
private theorem n4292_0_0j9 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4292_0_0v (by simp) n4292_0_0t9
private theorem n4292_0_0j4 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4292_valid endpointValue4293_valid endpointPass4292_4
private theorem n4292_0_0j10 : SpanFeatureComponent (atomOwner ⟨4292,by decide⟩) 127 (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) (⟨213147091,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4292_valid endpointValue4293_valid endpointPass4292_10
theorem atomReplay4292 : Numerics.SpanFeatureBounds (atomOwner ⟨4292,by decide⟩) (atomSpan ⟨4292,by decide⟩) (atomLeft ⟨4292,by decide⟩) (atomRight ⟨4292,by decide⟩) := by
  have hs : atomSpan ⟨4292,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4292,by decide⟩ = (⟨3596832431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4292,by decide⟩ = (⟨213147091,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4292_0_0j0
  · exact n4292_0_0j1
  · exact n4292_0_0j2
  · exact n4292_0_0j3
  · exact n4292_0_0j4
  · exact n4292_0_0j5
  · exact n4292_0_0j6
  · exact n4292_0_0j7
  · exact n4292_0_0j8
  · exact n4292_0_0j9
  · exact n4292_0_0j10
private theorem n4293_0_0j0 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t0
private theorem n4293_0_0j1 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t1
private theorem n4293_0_0j2 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t2
private theorem n4293_0_0j3 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t3
private theorem n4293_0_0j5 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t5
private theorem n4293_0_0j6 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4293_0_0v (fun _ => activeSpan127) n4293_0_0t6
private theorem n4293_0_0j7 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t7
private theorem n4293_0_0j8 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t8
private theorem n4293_0_0j9 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4293_0_0v (by simp) n4293_0_0t9
private theorem n4293_0_0j4 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4293_valid endpointValue4294_valid endpointPass4293_4
private theorem n4293_0_0j10 : SpanFeatureComponent (atomOwner ⟨4293,by decide⟩) 127 (⟨213147091,335544320,by decide,by decide⟩ : ℚ) (⟨449610263,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4293_valid endpointValue4294_valid endpointPass4293_10
theorem atomReplay4293 : Numerics.SpanFeatureBounds (atomOwner ⟨4293,by decide⟩) (atomSpan ⟨4293,by decide⟩) (atomLeft ⟨4293,by decide⟩) (atomRight ⟨4293,by decide⟩) := by
  have hs : atomSpan ⟨4293,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4293,by decide⟩ = (⟨213147091,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4293,by decide⟩ = (⟨449610263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4293_0_0j0
  · exact n4293_0_0j1
  · exact n4293_0_0j2
  · exact n4293_0_0j3
  · exact n4293_0_0j4
  · exact n4293_0_0j5
  · exact n4293_0_0j6
  · exact n4293_0_0j7
  · exact n4293_0_0j8
  · exact n4293_0_0j9
  · exact n4293_0_0j10
private theorem n4294_0_0j0 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t0
private theorem n4294_0_0j1 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t1
private theorem n4294_0_0j2 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t2
private theorem n4294_0_0j3 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t3
private theorem n4294_0_0j5 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t5
private theorem n4294_0_0j6 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4294_0_0v (fun _ => activeSpan127) n4294_0_0t6
private theorem n4294_0_0j7 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t7
private theorem n4294_0_0j8 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t8
private theorem n4294_0_0j9 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4294_0_0v (by simp) n4294_0_0t9
private theorem n4294_0_0j4 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4294_valid endpointValue4295_valid endpointPass4294_4
private theorem n4294_0_0j10 : SpanFeatureComponent (atomOwner ⟨4294,by decide⟩) 127 (⟨449610263,707788800,by decide,by decide⟩ : ℚ) (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4294_valid endpointValue4295_valid endpointPass4294_10
theorem atomReplay4294 : Numerics.SpanFeatureBounds (atomOwner ⟨4294,by decide⟩) (atomSpan ⟨4294,by decide⟩) (atomLeft ⟨4294,by decide⟩) (atomRight ⟨4294,by decide⟩) := by
  have hs : atomSpan ⟨4294,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4294,by decide⟩ = (⟨449610263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4294,by decide⟩ = (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4294_0_0j0
  · exact n4294_0_0j1
  · exact n4294_0_0j2
  · exact n4294_0_0j3
  · exact n4294_0_0j4
  · exact n4294_0_0j5
  · exact n4294_0_0j6
  · exact n4294_0_0j7
  · exact n4294_0_0j8
  · exact n4294_0_0j9
  · exact n4294_0_0j10
private theorem n4295_0_0j0 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t0
private theorem n4295_0_0j1 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t1
private theorem n4295_0_0j2 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t2
private theorem n4295_0_0j3 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t3
private theorem n4295_0_0j5 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t5
private theorem n4295_0_0j6 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4295_0_0v (fun _ => activeSpan127) n4295_0_0t6
private theorem n4295_0_0j7 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t7
private theorem n4295_0_0j8 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t8
private theorem n4295_0_0j9 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4295_0_0v (by simp) n4295_0_0t9
private theorem n4295_0_0j4 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4295_valid endpointValue4296_valid endpointPass4295_4
private theorem n4295_0_0j10 : SpanFeatureComponent (atomOwner ⟨4295,by decide⟩) 127 (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) (⟨133219727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4295_valid endpointValue4296_valid endpointPass4295_10
theorem atomReplay4295 : Numerics.SpanFeatureBounds (atomOwner ⟨4295,by decide⟩) (atomSpan ⟨4295,by decide⟩) (atomLeft ⟨4295,by decide⟩) (atomRight ⟨4295,by decide⟩) := by
  have hs : atomSpan ⟨4295,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4295,by decide⟩ = (⟨28775258083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4295,by decide⟩ = (⟨133219727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4295_0_0j0
  · exact n4295_0_0j1
  · exact n4295_0_0j2
  · exact n4295_0_0j3
  · exact n4295_0_0j4
  · exact n4295_0_0j5
  · exact n4295_0_0j6
  · exact n4295_0_0j7
  · exact n4295_0_0j8
  · exact n4295_0_0j9
  · exact n4295_0_0j10
private theorem n4296_0_0j0 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t0
private theorem n4296_0_0j1 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t1
private theorem n4296_0_0j2 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t2
private theorem n4296_0_0j3 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t3
private theorem n4296_0_0j5 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t5
private theorem n4296_0_0j6 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4296_0_0v (fun _ => activeSpan127) n4296_0_0t6
private theorem n4296_0_0j7 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t7
private theorem n4296_0_0j8 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t8
private theorem n4296_0_0j9 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4296_0_0v (by simp) n4296_0_0t9
private theorem n4296_0_0j4 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4296_valid endpointValue4297_valid endpointPass4296_4
private theorem n4296_0_0j10 : SpanFeatureComponent (atomOwner ⟨4296,by decide⟩) 127 (⟨133219727,209715200,by decide,by decide⟩ : ℚ) (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4296_valid endpointValue4297_valid endpointPass4296_10
theorem atomReplay4296 : Numerics.SpanFeatureBounds (atomOwner ⟨4296,by decide⟩) (atomSpan ⟨4296,by decide⟩) (atomLeft ⟨4296,by decide⟩) (atomRight ⟨4296,by decide⟩) := by
  have hs : atomSpan ⟨4296,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4296,by decide⟩ = (⟨133219727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4296,by decide⟩ = (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4296_0_0j0
  · exact n4296_0_0j1
  · exact n4296_0_0j2
  · exact n4296_0_0j3
  · exact n4296_0_0j4
  · exact n4296_0_0j5
  · exact n4296_0_0j6
  · exact n4296_0_0j7
  · exact n4296_0_0j8
  · exact n4296_0_0j9
  · exact n4296_0_0j10
private theorem n4297_0_0j0 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t0
private theorem n4297_0_0j1 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t1
private theorem n4297_0_0j2 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t2
private theorem n4297_0_0j3 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t3
private theorem n4297_0_0j5 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t5
private theorem n4297_0_0j6 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4297_0_0v (fun _ => activeSpan127) n4297_0_0t6
private theorem n4297_0_0j7 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t7
private theorem n4297_0_0j8 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t8
private theorem n4297_0_0j9 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4297_0_0v (by simp) n4297_0_0t9
private theorem n4297_0_0j4 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4297_valid endpointValue4298_valid endpointPass4297_4
private theorem n4297_0_0j10 : SpanFeatureComponent (atomOwner ⟨4297,by decide⟩) 127 (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) (⟨2248115,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4297_valid endpointValue4298_valid endpointPass4297_10
theorem atomReplay4297 : Numerics.SpanFeatureBounds (atomOwner ⟨4297,by decide⟩) (atomSpan ⟨4297,by decide⟩) (atomLeft ⟨4297,by decide⟩) (atomRight ⟨4297,by decide⟩) := by
  have hs : atomSpan ⟨4297,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4297,by decide⟩ = (⟨28775665673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4297,by decide⟩ = (⟨2248115,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4297_0_0j0
  · exact n4297_0_0j1
  · exact n4297_0_0j2
  · exact n4297_0_0j3
  · exact n4297_0_0j4
  · exact n4297_0_0j5
  · exact n4297_0_0j6
  · exact n4297_0_0j7
  · exact n4297_0_0j8
  · exact n4297_0_0j9
  · exact n4297_0_0j10
private theorem n4298_0_0j0 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t0
private theorem n4298_0_0j1 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t1
private theorem n4298_0_0j2 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t2
private theorem n4298_0_0j3 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t3
private theorem n4298_0_0j5 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t5
private theorem n4298_0_0j6 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4298_0_0v (fun _ => activeSpan127) n4298_0_0t6
private theorem n4298_0_0j7 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t7
private theorem n4298_0_0j8 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t8
private theorem n4298_0_0j9 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4298_0_0v (by simp) n4298_0_0t9
private theorem n4298_0_0j4 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4298_valid endpointValue4299_valid endpointPass4298_4
private theorem n4298_0_0j10 : SpanFeatureComponent (atomOwner ⟨4298,by decide⟩) 127 (⟨2248115,3538944,by decide,by decide⟩ : ℚ) (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4298_valid endpointValue4299_valid endpointPass4298_10
theorem atomReplay4298 : Numerics.SpanFeatureBounds (atomOwner ⟨4298,by decide⟩) (atomSpan ⟨4298,by decide⟩) (atomLeft ⟨4298,by decide⟩) (atomRight ⟨4298,by decide⟩) := by
  have hs : atomSpan ⟨4298,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4298,by decide⟩ = (⟨2248115,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4298,by decide⟩ = (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4298_0_0j0
  · exact n4298_0_0j1
  · exact n4298_0_0j2
  · exact n4298_0_0j3
  · exact n4298_0_0j4
  · exact n4298_0_0j5
  · exact n4298_0_0j6
  · exact n4298_0_0j7
  · exact n4298_0_0j8
  · exact n4298_0_0j9
  · exact n4298_0_0j10
private theorem n4299_0_0j0 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t0
private theorem n4299_0_0j1 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t1
private theorem n4299_0_0j2 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t2
private theorem n4299_0_0j3 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t3
private theorem n4299_0_0j5 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t5
private theorem n4299_0_0j6 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4299_0_0v (fun _ => activeSpan127) n4299_0_0t6
private theorem n4299_0_0j7 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t7
private theorem n4299_0_0j8 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t8
private theorem n4299_0_0j9 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4299_0_0v (by simp) n4299_0_0t9
private theorem n4299_0_0j4 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4299_valid endpointValue4300_valid endpointPass4299_4
private theorem n4299_0_0j10 : SpanFeatureComponent (atomOwner ⟨4299,by decide⟩) 127 (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4299_valid endpointValue4300_valid endpointPass4299_10
theorem atomReplay4299 : Numerics.SpanFeatureBounds (atomOwner ⟨4299,by decide⟩) (atomSpan ⟨4299,by decide⟩) (atomLeft ⟨4299,by decide⟩) (atomRight ⟨4299,by decide⟩) := by
  have hs : atomSpan ⟨4299,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4299,by decide⟩ = (⟨1065780741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4299,by decide⟩ = (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4299_0_0j0
  · exact n4299_0_0j1
  · exact n4299_0_0j2
  · exact n4299_0_0j3
  · exact n4299_0_0j4
  · exact n4299_0_0j5
  · exact n4299_0_0j6
  · exact n4299_0_0j7
  · exact n4299_0_0j8
  · exact n4299_0_0j9
  · exact n4299_0_0j10
private theorem n4300_0_0j0 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t0
private theorem n4300_0_0j1 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t1
private theorem n4300_0_0j2 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t2
private theorem n4300_0_0j3 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t3
private theorem n4300_0_0j5 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t5
private theorem n4300_0_0j6 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4300_0_0v (fun _ => activeSpan127) n4300_0_0t6
private theorem n4300_0_0j7 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t7
private theorem n4300_0_0j8 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t8
private theorem n4300_0_0j9 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4300_0_0v (by simp) n4300_0_0t9
private theorem n4300_0_0j4 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4300_valid endpointValue4301_valid endpointPass4300_4
private theorem n4300_0_0j10 : SpanFeatureComponent (atomOwner ⟨4300,by decide⟩) 127 (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4300_valid endpointValue4301_valid endpointPass4300_10
theorem atomReplay4300 : Numerics.SpanFeatureBounds (atomOwner ⟨4300,by decide⟩) (atomSpan ⟨4300,by decide⟩) (atomLeft ⟨4300,by decide⟩) (atomRight ⟨4300,by decide⟩) := by
  have hs : atomSpan ⟨4300,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4300,by decide⟩ = (⟨3597036211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4300,by decide⟩ = (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4300_0_0j0
  · exact n4300_0_0j1
  · exact n4300_0_0j2
  · exact n4300_0_0j3
  · exact n4300_0_0j4
  · exact n4300_0_0j5
  · exact n4300_0_0j6
  · exact n4300_0_0j7
  · exact n4300_0_0j8
  · exact n4300_0_0j9
  · exact n4300_0_0j10
private theorem n4301_0_0j0 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t0
private theorem n4301_0_0j1 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t1
private theorem n4301_0_0j2 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t2
private theorem n4301_0_0j3 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t3
private theorem n4301_0_0j5 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t5
private theorem n4301_0_0j6 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4301_0_0v (fun _ => activeSpan127) n4301_0_0t6
private theorem n4301_0_0j7 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t7
private theorem n4301_0_0j8 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t8
private theorem n4301_0_0j9 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4301_0_0v (by simp) n4301_0_0t9
private theorem n4301_0_0j4 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4301_valid endpointValue4302_valid endpointPass4301_4
private theorem n4301_0_0j10 : SpanFeatureComponent (atomOwner ⟨4301,by decide⟩) 127 (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) (⟨16653191,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4301_valid endpointValue4302_valid endpointPass4301_10
theorem atomReplay4301 : Numerics.SpanFeatureBounds (atomOwner ⟨4301,by decide⟩) (atomSpan ⟨4301,by decide⟩) (atomLeft ⟨4301,by decide⟩) (atomRight ⟨4301,by decide⟩) := by
  have hs : atomSpan ⟨4301,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4301,by decide⟩ = (⟨28776501037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4301,by decide⟩ = (⟨16653191,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4301_0_0j0
  · exact n4301_0_0j1
  · exact n4301_0_0j2
  · exact n4301_0_0j3
  · exact n4301_0_0j4
  · exact n4301_0_0j5
  · exact n4301_0_0j6
  · exact n4301_0_0j7
  · exact n4301_0_0j8
  · exact n4301_0_0j9
  · exact n4301_0_0j10
private theorem n4302_0_0j0 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t0
private theorem n4302_0_0j1 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t1
private theorem n4302_0_0j2 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t2
private theorem n4302_0_0j3 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t3
private theorem n4302_0_0j5 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t5
private theorem n4302_0_0j6 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4302_0_0v (fun _ => activeSpan127) n4302_0_0t6
private theorem n4302_0_0j7 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t7
private theorem n4302_0_0j8 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t8
private theorem n4302_0_0j9 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4302_0_0v (by simp) n4302_0_0t9
private theorem n4302_0_0j4 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4302_valid endpointValue4303_valid endpointPass4302_4
private theorem n4302_0_0j10 : SpanFeatureComponent (atomOwner ⟨4302,by decide⟩) 127 (⟨16653191,26214400,by decide,by decide⟩ : ℚ) (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4302_valid endpointValue4303_valid endpointPass4302_10
theorem atomReplay4302 : Numerics.SpanFeatureBounds (atomOwner ⟨4302,by decide⟩) (atomSpan ⟨4302,by decide⟩) (atomLeft ⟨4302,by decide⟩) (atomRight ⟨4302,by decide⟩) := by
  have hs : atomSpan ⟨4302,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4302,by decide⟩ = (⟨16653191,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4302,by decide⟩ = (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4302_0_0j0
  · exact n4302_0_0j1
  · exact n4302_0_0j2
  · exact n4302_0_0j3
  · exact n4302_0_0j4
  · exact n4302_0_0j5
  · exact n4302_0_0j6
  · exact n4302_0_0j7
  · exact n4302_0_0j8
  · exact n4302_0_0j9
  · exact n4302_0_0j10
private theorem n4303_0_0j0 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t0
private theorem n4303_0_0j1 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t1
private theorem n4303_0_0j2 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t2
private theorem n4303_0_0j3 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t3
private theorem n4303_0_0j5 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t5
private theorem n4303_0_0j6 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4303_0_0v (fun _ => activeSpan127) n4303_0_0t6
private theorem n4303_0_0j7 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t7
private theorem n4303_0_0j8 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t8
private theorem n4303_0_0j9 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4303_0_0v (by simp) n4303_0_0t9
private theorem n4303_0_0j4 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4303_valid endpointValue4304_valid endpointPass4303_4
private theorem n4303_0_0j10 : SpanFeatureComponent (atomOwner ⟨4303,by decide⟩) 127 (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4303_valid endpointValue4304_valid endpointPass4303_10
theorem atomReplay4303 : Numerics.SpanFeatureBounds (atomOwner ⟨4303,by decide⟩) (atomSpan ⟨4303,by decide⟩) (atomLeft ⟨4303,by decide⟩) (atomRight ⟨4303,by decide⟩) := by
  have hs : atomSpan ⟨4303,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4303,by decide⟩ = (⟨5755385743,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4303,by decide⟩ = (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4303_0_0j0
  · exact n4303_0_0j1
  · exact n4303_0_0j2
  · exact n4303_0_0j3
  · exact n4303_0_0j4
  · exact n4303_0_0j5
  · exact n4303_0_0j6
  · exact n4303_0_0j7
  · exact n4303_0_0j8
  · exact n4303_0_0j9
  · exact n4303_0_0j10
private theorem n4304_0_0j0 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t0
private theorem n4304_0_0j1 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t1
private theorem n4304_0_0j2 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t2
private theorem n4304_0_0j3 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t3
private theorem n4304_0_0j5 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t5
private theorem n4304_0_0j6 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4304_0_0v (fun _ => activeSpan127) n4304_0_0t6
private theorem n4304_0_0j7 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t7
private theorem n4304_0_0j8 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t8
private theorem n4304_0_0j9 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4304_0_0v (by simp) n4304_0_0t9
private theorem n4304_0_0j4 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4304_valid endpointValue4305_valid endpointPass4304_4
private theorem n4304_0_0j10 : SpanFeatureComponent (atomOwner ⟨4304,by decide⟩) 127 (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4304_valid endpointValue4305_valid endpointPass4304_10
theorem atomReplay4304 : Numerics.SpanFeatureBounds (atomOwner ⟨4304,by decide⟩) (atomSpan ⟨4304,by decide⟩) (atomLeft ⟨4304,by decide⟩) (atomRight ⟨4304,by decide⟩) := by
  have hs : atomSpan ⟨4304,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4304,by decide⟩ = (⟨3597143129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4304,by decide⟩ = (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4304_0_0j0
  · exact n4304_0_0j1
  · exact n4304_0_0j2
  · exact n4304_0_0j3
  · exact n4304_0_0j4
  · exact n4304_0_0j5
  · exact n4304_0_0j6
  · exact n4304_0_0j7
  · exact n4304_0_0j8
  · exact n4304_0_0j9
  · exact n4304_0_0j10
private theorem n4305_0_0j0 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t0
private theorem n4305_0_0j1 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t1
private theorem n4305_0_0j2 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t2
private theorem n4305_0_0j3 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t3
private theorem n4305_0_0j5 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t5
private theorem n4305_0_0j6 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4305_0_0v (fun _ => activeSpan127) n4305_0_0t6
private theorem n4305_0_0j7 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t7
private theorem n4305_0_0j8 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t8
private theorem n4305_0_0j9 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4305_0_0v (by simp) n4305_0_0t9
private theorem n4305_0_0j4 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4305_valid endpointValue4306_valid endpointPass4305_4
private theorem n4305_0_0j10 : SpanFeatureComponent (atomOwner ⟨4305,by decide⟩) 127 (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) (⟨7025777,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4305_valid endpointValue4306_valid endpointPass4305_10
theorem atomReplay4305 : Numerics.SpanFeatureBounds (atomOwner ⟨4305,by decide⟩) (atomSpan ⟨4305,by decide⟩) (atomLeft ⟨4305,by decide⟩) (atomRight ⟨4305,by decide⟩) := by
  have hs : atomSpan ⟨4305,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4305,by decide⟩ = (⟨1065828259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4305,by decide⟩ = (⟨7025777,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4305_0_0j0
  · exact n4305_0_0j1
  · exact n4305_0_0j2
  · exact n4305_0_0j3
  · exact n4305_0_0j4
  · exact n4305_0_0j5
  · exact n4305_0_0j6
  · exact n4305_0_0j7
  · exact n4305_0_0j8
  · exact n4305_0_0j9
  · exact n4305_0_0j10
private theorem n4306_0_0j0 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t0
private theorem n4306_0_0j1 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t1
private theorem n4306_0_0j2 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t2
private theorem n4306_0_0j3 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t3
private theorem n4306_0_0j5 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t5
private theorem n4306_0_0j6 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4306_0_0v (fun _ => activeSpan127) n4306_0_0t6
private theorem n4306_0_0j7 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t7
private theorem n4306_0_0j8 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t8
private theorem n4306_0_0j9 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4306_0_0v (by simp) n4306_0_0t9
private theorem n4306_0_0j4 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4306_valid endpointValue4307_valid endpointPass4306_4
private theorem n4306_0_0j10 : SpanFeatureComponent (atomOwner ⟨4306,by decide⟩) 127 (⟨7025777,11059200,by decide,by decide⟩ : ℚ) (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4306_valid endpointValue4307_valid endpointPass4306_10
theorem atomReplay4306 : Numerics.SpanFeatureBounds (atomOwner ⟨4306,by decide⟩) (atomSpan ⟨4306,by decide⟩) (atomLeft ⟨4306,by decide⟩) (atomRight ⟨4306,by decide⟩) := by
  have hs : atomSpan ⟨4306,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4306,by decide⟩ = (⟨7025777,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4306,by decide⟩ = (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4306_0_0j0
  · exact n4306_0_0j1
  · exact n4306_0_0j2
  · exact n4306_0_0j3
  · exact n4306_0_0j4
  · exact n4306_0_0j5
  · exact n4306_0_0j6
  · exact n4306_0_0j7
  · exact n4306_0_0j8
  · exact n4306_0_0j9
  · exact n4306_0_0j10
private theorem n4307_0_0j0 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t0
private theorem n4307_0_0j1 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t1
private theorem n4307_0_0j2 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t2
private theorem n4307_0_0j3 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t3
private theorem n4307_0_0j5 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t5
private theorem n4307_0_0j6 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4307_0_0v (fun _ => activeSpan127) n4307_0_0t6
private theorem n4307_0_0j7 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t7
private theorem n4307_0_0j8 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t8
private theorem n4307_0_0j9 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4307_0_0v (by simp) n4307_0_0t9
private theorem n4307_0_0j4 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4307_valid endpointValue4308_valid endpointPass4307_4
private theorem n4307_0_0j10 : SpanFeatureComponent (atomOwner ⟨4307,by decide⟩) 127 (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) (⟨26646321,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4307_valid endpointValue4308_valid endpointPass4307_10
theorem atomReplay4307 : Numerics.SpanFeatureBounds (atomOwner ⟨4307,by decide⟩) (atomSpan ⟨4307,by decide⟩) (atomLeft ⟨4307,by decide⟩) (atomRight ⟨4307,by decide⟩) := by
  have hs : atomSpan ⟨4307,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4307,by decide⟩ = (⟨28777803823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4307,by decide⟩ = (⟨26646321,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4307_0_0j0
  · exact n4307_0_0j1
  · exact n4307_0_0j2
  · exact n4307_0_0j3
  · exact n4307_0_0j4
  · exact n4307_0_0j5
  · exact n4307_0_0j6
  · exact n4307_0_0j7
  · exact n4307_0_0j8
  · exact n4307_0_0j9
  · exact n4307_0_0j10
private theorem n4308_0_0j0 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t0
private theorem n4308_0_0j1 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t1
private theorem n4308_0_0j2 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t2
private theorem n4308_0_0j3 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t3
private theorem n4308_0_0j5 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t5
private theorem n4308_0_0j6 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4308_0_0v (fun _ => activeSpan127) n4308_0_0t6
private theorem n4308_0_0j7 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t7
private theorem n4308_0_0j8 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t8
private theorem n4308_0_0j9 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4308_0_0v (by simp) n4308_0_0t9
private theorem n4308_0_0j4 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4308_valid endpointValue4309_valid endpointPass4308_4
private theorem n4308_0_0j10 : SpanFeatureComponent (atomOwner ⟨4308,by decide⟩) 127 (⟨26646321,41943040,by decide,by decide⟩ : ℚ) (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4308_valid endpointValue4309_valid endpointPass4308_10
theorem atomReplay4308 : Numerics.SpanFeatureBounds (atomOwner ⟨4308,by decide⟩) (atomSpan ⟨4308,by decide⟩) (atomLeft ⟨4308,by decide⟩) (atomRight ⟨4308,by decide⟩) := by
  have hs : atomSpan ⟨4308,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4308,by decide⟩ = (⟨26646321,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4308,by decide⟩ = (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4308_0_0j0
  · exact n4308_0_0j1
  · exact n4308_0_0j2
  · exact n4308_0_0j3
  · exact n4308_0_0j4
  · exact n4308_0_0j5
  · exact n4308_0_0j6
  · exact n4308_0_0j7
  · exact n4308_0_0j8
  · exact n4308_0_0j9
  · exact n4308_0_0j10
private theorem n4309_0_0j0 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t0
private theorem n4309_0_0j1 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t1
private theorem n4309_0_0j2 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t2
private theorem n4309_0_0j3 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t3
private theorem n4309_0_0j5 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t5
private theorem n4309_0_0j6 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4309_0_0v (fun _ => activeSpan127) n4309_0_0t6
private theorem n4309_0_0j7 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t7
private theorem n4309_0_0j8 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t8
private theorem n4309_0_0j9 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4309_0_0v (by simp) n4309_0_0t9
private theorem n4309_0_0j4 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4309_valid endpointValue4310_valid endpointPass4309_4
private theorem n4309_0_0j10 : SpanFeatureComponent (atomOwner ⟨4309,by decide⟩) 127 (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) (⟨449663707,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4309_valid endpointValue4310_valid endpointPass4309_10
theorem atomReplay4309 : Numerics.SpanFeatureBounds (atomOwner ⟨4309,by decide⟩) (atomSpan ⟨4309,by decide⟩) (atomLeft ⟨4309,by decide⟩) (atomRight ⟨4309,by decide⟩) := by
  have hs : atomSpan ⟨4309,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4309,by decide⟩ = (⟨28778251157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4309,by decide⟩ = (⟨449663707,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4309_0_0j0
  · exact n4309_0_0j1
  · exact n4309_0_0j2
  · exact n4309_0_0j3
  · exact n4309_0_0j4
  · exact n4309_0_0j5
  · exact n4309_0_0j6
  · exact n4309_0_0j7
  · exact n4309_0_0j8
  · exact n4309_0_0j9
  · exact n4309_0_0j10
private theorem n4310_0_0j0 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t0
private theorem n4310_0_0j1 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t1
private theorem n4310_0_0j2 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t2
private theorem n4310_0_0j3 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t3
private theorem n4310_0_0j5 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t5
private theorem n4310_0_0j6 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4310_0_0v (fun _ => activeSpan127) n4310_0_0t6
private theorem n4310_0_0j7 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t7
private theorem n4310_0_0j8 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t8
private theorem n4310_0_0j9 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4310_0_0v (by simp) n4310_0_0t9
private theorem n4310_0_0j4 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4310_valid endpointValue4311_valid endpointPass4310_4
private theorem n4310_0_0j10 : SpanFeatureComponent (atomOwner ⟨4310,by decide⟩) 127 (⟨449663707,707788800,by decide,by decide⟩ : ℚ) (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4310_valid endpointValue4311_valid endpointPass4310_10
theorem atomReplay4310 : Numerics.SpanFeatureBounds (atomOwner ⟨4310,by decide⟩) (atomSpan ⟨4310,by decide⟩) (atomLeft ⟨4310,by decide⟩) (atomRight ⟨4310,by decide⟩) := by
  have hs : atomSpan ⟨4310,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4310,by decide⟩ = (⟨449663707,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4310,by decide⟩ = (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4310_0_0j0
  · exact n4310_0_0j1
  · exact n4310_0_0j2
  · exact n4310_0_0j3
  · exact n4310_0_0j4
  · exact n4310_0_0j5
  · exact n4310_0_0j6
  · exact n4310_0_0j7
  · exact n4310_0_0j8
  · exact n4310_0_0j9
  · exact n4310_0_0j10
private theorem n4311_0_0j0 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t0
private theorem n4311_0_0j1 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t1
private theorem n4311_0_0j2 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t2
private theorem n4311_0_0j3 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t3
private theorem n4311_0_0j5 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t5
private theorem n4311_0_0j6 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4311_0_0v (fun _ => activeSpan127) n4311_0_0t6
private theorem n4311_0_0j7 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t7
private theorem n4311_0_0j8 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t8
private theorem n4311_0_0j9 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4311_0_0v (by simp) n4311_0_0t9
private theorem n4311_0_0j4 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4311_valid endpointValue4312_valid endpointPass4311_4
private theorem n4311_0_0j10 : SpanFeatureComponent (atomOwner ⟨4311,by decide⟩) 127 (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4311_valid endpointValue4312_valid endpointPass4311_10
theorem atomReplay4311 : Numerics.SpanFeatureBounds (atomOwner ⟨4311,by decide⟩) (atomSpan ⟨4311,by decide⟩) (atomLeft ⟨4311,by decide⟩) (atomRight ⟨4311,by decide⟩) := by
  have hs : atomSpan ⟨4311,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4311,by decide⟩ = (⟨1065877961,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4311,by decide⟩ = (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4311_0_0j0
  · exact n4311_0_0j1
  · exact n4311_0_0j2
  · exact n4311_0_0j3
  · exact n4311_0_0j4
  · exact n4311_0_0j5
  · exact n4311_0_0j6
  · exact n4311_0_0j7
  · exact n4311_0_0j8
  · exact n4311_0_0j9
  · exact n4311_0_0j10
private theorem n4312_0_0j0 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t0
private theorem n4312_0_0j1 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t1
private theorem n4312_0_0j2 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t2
private theorem n4312_0_0j3 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t3
private theorem n4312_0_0j5 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t5
private theorem n4312_0_0j6 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4312_0_0v (fun _ => activeSpan127) n4312_0_0t6
private theorem n4312_0_0j7 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t7
private theorem n4312_0_0j8 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t8
private theorem n4312_0_0j9 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4312_0_0v (by simp) n4312_0_0t9
private theorem n4312_0_0j4 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4312_valid endpointValue4313_valid endpointPass4312_4
private theorem n4312_0_0j10 : SpanFeatureComponent (atomOwner ⟨4312,by decide⟩) 127 (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4312_valid endpointValue4313_valid endpointPass4312_10
theorem atomReplay4312 : Numerics.SpanFeatureBounds (atomOwner ⟨4312,by decide⟩) (atomSpan ⟨4312,by decide⟩) (atomLeft ⟨4312,by decide⟩) (atomRight ⟨4312,by decide⟩) := by
  have hs : atomSpan ⟨4312,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4312,by decide⟩ = (⟨3597366781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4312,by decide⟩ = (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4312_0_0j0
  · exact n4312_0_0j1
  · exact n4312_0_0j2
  · exact n4312_0_0j3
  · exact n4312_0_0j4
  · exact n4312_0_0j5
  · exact n4312_0_0j6
  · exact n4312_0_0j7
  · exact n4312_0_0j8
  · exact n4312_0_0j9
  · exact n4312_0_0j10
private theorem n4313_0_0j0 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t0
private theorem n4313_0_0j1 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t1
private theorem n4313_0_0j2 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t2
private theorem n4313_0_0j3 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t3
private theorem n4313_0_0j5 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t5
private theorem n4313_0_0j6 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4313_0_0v (fun _ => activeSpan127) n4313_0_0t6
private theorem n4313_0_0j7 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t7
private theorem n4313_0_0j8 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t8
private theorem n4313_0_0j9 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4313_0_0v (by simp) n4313_0_0t9
private theorem n4313_0_0j4 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4313_valid endpointValue4314_valid endpointPass4313_4
private theorem n4313_0_0j10 : SpanFeatureComponent (atomOwner ⟨4313,by decide⟩) 127 (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) (⟨2081843,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4313_valid endpointValue4314_valid endpointPass4313_10
theorem atomReplay4313 : Numerics.SpanFeatureBounds (atomOwner ⟨4313,by decide⟩) (atomSpan ⟨4313,by decide⟩) (atomLeft ⟨4313,by decide⟩) (atomRight ⟨4313,by decide⟩) := by
  have hs : atomSpan ⟨4313,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4313,by decide⟩ = (⟨5755833029,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4313,by decide⟩ = (⟨2081843,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4313_0_0j0
  · exact n4313_0_0j1
  · exact n4313_0_0j2
  · exact n4313_0_0j3
  · exact n4313_0_0j4
  · exact n4313_0_0j5
  · exact n4313_0_0j6
  · exact n4313_0_0j7
  · exact n4313_0_0j8
  · exact n4313_0_0j9
  · exact n4313_0_0j10
private theorem n4314_0_0j0 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t0
private theorem n4314_0_0j1 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t1
private theorem n4314_0_0j2 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t2
private theorem n4314_0_0j3 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t3
private theorem n4314_0_0j5 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t5
private theorem n4314_0_0j6 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4314_0_0v (fun _ => activeSpan127) n4314_0_0t6
private theorem n4314_0_0j7 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t7
private theorem n4314_0_0j8 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t8
private theorem n4314_0_0j9 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4314_0_0v (by simp) n4314_0_0t9
private theorem n4314_0_0j4 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4314_valid endpointValue4315_valid endpointPass4314_4
private theorem n4314_0_0j10 : SpanFeatureComponent (atomOwner ⟨4314,by decide⟩) 127 (⟨2081843,3276800,by decide,by decide⟩ : ℚ) (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4314_valid endpointValue4315_valid endpointPass4314_10
theorem atomReplay4314 : Numerics.SpanFeatureBounds (atomOwner ⟨4314,by decide⟩) (atomSpan ⟨4314,by decide⟩) (atomLeft ⟨4314,by decide⟩) (atomRight ⟨4314,by decide⟩) := by
  have hs : atomSpan ⟨4314,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4314,by decide⟩ = (⟨2081843,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4314,by decide⟩ = (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4314_0_0j0
  · exact n4314_0_0j1
  · exact n4314_0_0j2
  · exact n4314_0_0j3
  · exact n4314_0_0j4
  · exact n4314_0_0j5
  · exact n4314_0_0j6
  · exact n4314_0_0j7
  · exact n4314_0_0j8
  · exact n4314_0_0j9
  · exact n4314_0_0j10
private theorem n4315_0_0j0 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t0
private theorem n4315_0_0j1 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t1
private theorem n4315_0_0j2 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t2
private theorem n4315_0_0j3 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t3
private theorem n4315_0_0j5 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t5
private theorem n4315_0_0j6 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4315_0_0v (fun _ => activeSpan127) n4315_0_0t6
private theorem n4315_0_0j7 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t7
private theorem n4315_0_0j8 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t8
private theorem n4315_0_0j9 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4315_0_0v (by simp) n4315_0_0t9
private theorem n4315_0_0j4 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4315_valid endpointValue4316_valid endpointPass4315_4
private theorem n4315_0_0j10 : SpanFeatureComponent (atomOwner ⟨4315,by decide⟩) 127 (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4315_valid endpointValue4316_valid endpointPass4315_10
theorem atomReplay4315 : Numerics.SpanFeatureBounds (atomOwner ⟨4315,by decide⟩) (atomSpan ⟨4315,by decide⟩) (atomLeft ⟨4315,by decide⟩) (atomRight ⟨4315,by decide⟩) := by
  have hs : atomSpan ⟨4315,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4315,by decide⟩ = (⟨28779631703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4315,by decide⟩ = (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4315_0_0j0
  · exact n4315_0_0j1
  · exact n4315_0_0j2
  · exact n4315_0_0j3
  · exact n4315_0_0j4
  · exact n4315_0_0j5
  · exact n4315_0_0j6
  · exact n4315_0_0j7
  · exact n4315_0_0j8
  · exact n4315_0_0j9
  · exact n4315_0_0j10
private theorem n4316_0_0j0 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t0
private theorem n4316_0_0j1 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t1
private theorem n4316_0_0j2 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t2
private theorem n4316_0_0j3 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t3
private theorem n4316_0_0j5 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t5
private theorem n4316_0_0j6 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4316_0_0v (fun _ => activeSpan127) n4316_0_0t6
private theorem n4316_0_0j7 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t7
private theorem n4316_0_0j8 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t8
private theorem n4316_0_0j9 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4316_0_0v (by simp) n4316_0_0t9
private theorem n4316_0_0j4 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4316_valid endpointValue4317_valid endpointPass4316_4
private theorem n4316_0_0j10 : SpanFeatureComponent (atomOwner ⟨4316,by decide⟩) 127 (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4316_valid endpointValue4317_valid endpointPass4316_10
theorem atomReplay4316 : Numerics.SpanFeatureBounds (atomOwner ⟨4316,by decide⟩) (atomSpan ⟨4316,by decide⟩) (atomLeft ⟨4316,by decide⟩) (atomRight ⟨4316,by decide⟩) := by
  have hs : atomSpan ⟨4316,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4316,by decide⟩ = (⟨3597483419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4316,by decide⟩ = (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4316_0_0j0
  · exact n4316_0_0j1
  · exact n4316_0_0j2
  · exact n4316_0_0j3
  · exact n4316_0_0j4
  · exact n4316_0_0j5
  · exact n4316_0_0j6
  · exact n4316_0_0j7
  · exact n4316_0_0j8
  · exact n4316_0_0j9
  · exact n4316_0_0j10
private theorem n4317_0_0j0 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t0
private theorem n4317_0_0j1 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t1
private theorem n4317_0_0j2 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t2
private theorem n4317_0_0j3 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t3
private theorem n4317_0_0j5 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t5
private theorem n4317_0_0j6 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4317_0_0v (fun _ => activeSpan127) n4317_0_0t6
private theorem n4317_0_0j7 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t7
private theorem n4317_0_0j8 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t8
private theorem n4317_0_0j9 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4317_0_0v (by simp) n4317_0_0t9
private theorem n4317_0_0j4 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4317_valid endpointValue4318_valid endpointPass4317_4
private theorem n4317_0_0j10 : SpanFeatureComponent (atomOwner ⟨4317,by decide⟩) 127 (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) (⟨89938573,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4317_valid endpointValue4318_valid endpointPass4317_10
theorem atomReplay4317 : Numerics.SpanFeatureBounds (atomOwner ⟨4317,by decide⟩) (atomSpan ⟨4317,by decide⟩) (atomLeft ⟨4317,by decide⟩) (atomRight ⟨4317,by decide⟩) := by
  have hs : atomSpan ⟨4317,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4317,by decide⟩ = (⟨1065929799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4317,by decide⟩ = (⟨89938573,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4317_0_0j0
  · exact n4317_0_0j1
  · exact n4317_0_0j2
  · exact n4317_0_0j3
  · exact n4317_0_0j4
  · exact n4317_0_0j5
  · exact n4317_0_0j6
  · exact n4317_0_0j7
  · exact n4317_0_0j8
  · exact n4317_0_0j9
  · exact n4317_0_0j10
private theorem n4318_0_0j0 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t0
private theorem n4318_0_0j1 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t1
private theorem n4318_0_0j2 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t2
private theorem n4318_0_0j3 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t3
private theorem n4318_0_0j5 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t5
private theorem n4318_0_0j6 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4318_0_0v (fun _ => activeSpan127) n4318_0_0t6
private theorem n4318_0_0j7 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t7
private theorem n4318_0_0j8 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t8
private theorem n4318_0_0j9 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4318_0_0v (by simp) n4318_0_0t9
private theorem n4318_0_0j4 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4318_valid endpointValue4319_valid endpointPass4318_4
private theorem n4318_0_0j10 : SpanFeatureComponent (atomOwner ⟨4318,by decide⟩) 127 (⟨89938573,141557760,by decide,by decide⟩ : ℚ) (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4318_valid endpointValue4319_valid endpointPass4318_10
theorem atomReplay4318 : Numerics.SpanFeatureBounds (atomOwner ⟨4318,by decide⟩) (atomSpan ⟨4318,by decide⟩) (atomLeft ⟨4318,by decide⟩) (atomRight ⟨4318,by decide⟩) := by
  have hs : atomSpan ⟨4318,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4318,by decide⟩ = (⟨89938573,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4318,by decide⟩ = (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4318_0_0j0
  · exact n4318_0_0j1
  · exact n4318_0_0j2
  · exact n4318_0_0j3
  · exact n4318_0_0j4
  · exact n4318_0_0j5
  · exact n4318_0_0j6
  · exact n4318_0_0j7
  · exact n4318_0_0j8
  · exact n4318_0_0j9
  · exact n4318_0_0j10
private theorem n4319_0_0j0 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t0
private theorem n4319_0_0j1 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t1
private theorem n4319_0_0j2 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t2
private theorem n4319_0_0j3 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t3
private theorem n4319_0_0j5 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t5
private theorem n4319_0_0j6 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4319_0_0v (fun _ => activeSpan127) n4319_0_0t6
private theorem n4319_0_0j7 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t7
private theorem n4319_0_0j8 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t8
private theorem n4319_0_0j9 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4319_0_0v (by simp) n4319_0_0t9
private theorem n4319_0_0j4 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4319_valid endpointValue4320_valid endpointPass4319_4
private theorem n4319_0_0j10 : SpanFeatureComponent (atomOwner ⟨4319,by decide⟩) 127 (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) (⟨133244563,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4319_valid endpointValue4320_valid endpointPass4319_10
theorem atomReplay4319 : Numerics.SpanFeatureBounds (atomOwner ⟨4319,by decide⟩) (atomSpan ⟨4319,by decide⟩) (atomLeft ⟨4319,by decide⟩) (atomRight ⟨4319,by decide⟩) := by
  have hs : atomSpan ⟨4319,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4319,by decide⟩ = (⟨28780583707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4319,by decide⟩ = (⟨133244563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4319_0_0j0
  · exact n4319_0_0j1
  · exact n4319_0_0j2
  · exact n4319_0_0j3
  · exact n4319_0_0j4
  · exact n4319_0_0j5
  · exact n4319_0_0j6
  · exact n4319_0_0j7
  · exact n4319_0_0j8
  · exact n4319_0_0j9
  · exact n4319_0_0j10

theorem replayPart134 : CoversIndices AtomReplayed 4288 4320 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4288 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4288
  · intro h
    exact atomReplay4289
  · intro h
    exact atomReplay4290
  · intro h
    exact atomReplay4291
  · intro h
    exact atomReplay4292
  · intro h
    exact atomReplay4293
  · intro h
    exact atomReplay4294
  · intro h
    exact atomReplay4295
  · intro h
    exact atomReplay4296
  · intro h
    exact atomReplay4297
  · intro h
    exact atomReplay4298
  · intro h
    exact atomReplay4299
  · intro h
    exact atomReplay4300
  · intro h
    exact atomReplay4301
  · intro h
    exact atomReplay4302
  · intro h
    exact atomReplay4303
  · intro h
    exact atomReplay4304
  · intro h
    exact atomReplay4305
  · intro h
    exact atomReplay4306
  · intro h
    exact atomReplay4307
  · intro h
    exact atomReplay4308
  · intro h
    exact atomReplay4309
  · intro h
    exact atomReplay4310
  · intro h
    exact atomReplay4311
  · intro h
    exact atomReplay4312
  · intro h
    exact atomReplay4313
  · intro h
    exact atomReplay4314
  · intro h
    exact atomReplay4315
  · intro h
    exact atomReplay4316
  · intro h
    exact atomReplay4317
  · intro h
    exact atomReplay4318
  · intro h
    exact atomReplay4319
end Frankl.CertificateFeature
