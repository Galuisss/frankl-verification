import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part147
import Frankl.CertificateFeatureReplay.Part145
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4704_0_0j0 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t0
private theorem n4704_0_0j1 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t1
private theorem n4704_0_0j2 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t2
private theorem n4704_0_0j3 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t3
private theorem n4704_0_0j5 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t5
private theorem n4704_0_0j6 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4704_0_0v (fun _ => activeSpan127) n4704_0_0t6
private theorem n4704_0_0j7 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t7
private theorem n4704_0_0j8 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t8
private theorem n4704_0_0j9 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4704_0_0v (by simp) n4704_0_0t9
private theorem n4704_0_0j4 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4704_valid endpointValue4705_valid endpointPass4704_4
private theorem n4704_0_0j10 : SpanFeatureComponent (atomOwner ⟨4704,by decide⟩) 127 (⟨133942227,209715200,by decide,by decide⟩ : ℚ) (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4704_valid endpointValue4705_valid endpointPass4704_10
theorem atomReplay4704 : Numerics.SpanFeatureBounds (atomOwner ⟨4704,by decide⟩) (atomSpan ⟨4704,by decide⟩) (atomLeft ⟨4704,by decide⟩) (atomRight ⟨4704,by decide⟩) := by
  have hs : atomSpan ⟨4704,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4704,by decide⟩ = (⟨133942227,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4704,by decide⟩ = (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4704_0_0j0
  · exact n4704_0_0j1
  · exact n4704_0_0j2
  · exact n4704_0_0j3
  · exact n4704_0_0j4
  · exact n4704_0_0j5
  · exact n4704_0_0j6
  · exact n4704_0_0j7
  · exact n4704_0_0j8
  · exact n4704_0_0j9
  · exact n4704_0_0j10
private theorem n4705_0_0j0 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t0
private theorem n4705_0_0j1 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t1
private theorem n4705_0_0j2 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t2
private theorem n4705_0_0j3 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t3
private theorem n4705_0_0j5 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t5
private theorem n4705_0_0j6 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4705_0_0v (fun _ => activeSpan127) n4705_0_0t6
private theorem n4705_0_0j7 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t7
private theorem n4705_0_0j8 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t8
private theorem n4705_0_0j9 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4705_0_0v (by simp) n4705_0_0t9
private theorem n4705_0_0j4 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4705_valid endpointValue4706_valid endpointPass4705_4
private theorem n4705_0_0j10 : SpanFeatureComponent (atomOwner ⟨4705,by decide⟩) 127 (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) (⟨3449,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4705_valid endpointValue4706_valid endpointPass4705_10
theorem atomReplay4705 : Numerics.SpanFeatureBounds (atomOwner ⟨4705,by decide⟩) (atomSpan ⟨4705,by decide⟩) (atomLeft ⟨4705,by decide⟩) (atomRight ⟨4705,by decide⟩) := by
  have hs : atomSpan ⟨4705,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4705,by decide⟩ = (⟨28931915393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4705,by decide⟩ = (⟨3449,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4705_0_0j0
  · exact n4705_0_0j1
  · exact n4705_0_0j2
  · exact n4705_0_0j3
  · exact n4705_0_0j4
  · exact n4705_0_0j5
  · exact n4705_0_0j6
  · exact n4705_0_0j7
  · exact n4705_0_0j8
  · exact n4705_0_0j9
  · exact n4705_0_0j10
private theorem n4706_0_0j0 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t0
private theorem n4706_0_0j1 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t1
private theorem n4706_0_0j2 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t2
private theorem n4706_0_0j3 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t3
private theorem n4706_0_0j5 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t5
private theorem n4706_0_0j6 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4706_0_0v (fun _ => activeSpan127) n4706_0_0t6
private theorem n4706_0_0j7 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t7
private theorem n4706_0_0j8 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t8
private theorem n4706_0_0j9 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4706_0_0v (by simp) n4706_0_0t9
private theorem n4706_0_0j4 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4706_valid endpointValue4707_valid endpointPass4706_4
private theorem n4706_0_0j10 : SpanFeatureComponent (atomOwner ⟨4706,by decide⟩) 127 (⟨3449,5400,by decide,by decide⟩ : ℚ) (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4706_valid endpointValue4707_valid endpointPass4706_10
theorem atomReplay4706 : Numerics.SpanFeatureBounds (atomOwner ⟨4706,by decide⟩) (atomSpan ⟨4706,by decide⟩) (atomLeft ⟨4706,by decide⟩) (atomRight ⟨4706,by decide⟩) := by
  have hs : atomSpan ⟨4706,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4706,by decide⟩ = (⟨3449,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4706,by decide⟩ = (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4706_0_0j0
  · exact n4706_0_0j1
  · exact n4706_0_0j2
  · exact n4706_0_0j3
  · exact n4706_0_0j4
  · exact n4706_0_0j5
  · exact n4706_0_0j6
  · exact n4706_0_0j7
  · exact n4706_0_0j8
  · exact n4706_0_0j9
  · exact n4706_0_0j10
private theorem n4707_0_0j0 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t0
private theorem n4707_0_0j1 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t1
private theorem n4707_0_0j2 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t2
private theorem n4707_0_0j3 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t3
private theorem n4707_0_0j5 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t5
private theorem n4707_0_0j6 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4707_0_0v (fun _ => activeSpan127) n4707_0_0t6
private theorem n4707_0_0j7 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t7
private theorem n4707_0_0j8 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t8
private theorem n4707_0_0j9 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4707_0_0v (by simp) n4707_0_0t9
private theorem n4707_0_0j4 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4707_valid endpointValue4708_valid endpointPass4707_4
private theorem n4707_0_0j10 : SpanFeatureComponent (atomOwner ⟨4707,by decide⟩) 127 (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4707_valid endpointValue4708_valid endpointPass4707_10
theorem atomReplay4707 : Numerics.SpanFeatureBounds (atomOwner ⟨4707,by decide⟩) (atomSpan ⟨4707,by decide⟩) (atomLeft ⟨4707,by decide⟩) (atomRight ⟨4707,by decide⟩) := by
  have hs : atomSpan ⟨4707,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4707,by decide⟩ = (⟨1071581549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4707,by decide⟩ = (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4707_0_0j0
  · exact n4707_0_0j1
  · exact n4707_0_0j2
  · exact n4707_0_0j3
  · exact n4707_0_0j4
  · exact n4707_0_0j5
  · exact n4707_0_0j6
  · exact n4707_0_0j7
  · exact n4707_0_0j8
  · exact n4707_0_0j9
  · exact n4707_0_0j10
private theorem n4708_0_0j0 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t0
private theorem n4708_0_0j1 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t1
private theorem n4708_0_0j2 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t2
private theorem n4708_0_0j3 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t3
private theorem n4708_0_0j5 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t5
private theorem n4708_0_0j6 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4708_0_0v (fun _ => activeSpan127) n4708_0_0t6
private theorem n4708_0_0j7 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t7
private theorem n4708_0_0j8 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t8
private theorem n4708_0_0j9 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4708_0_0v (by simp) n4708_0_0t9
private theorem n4708_0_0j4 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4708_valid endpointValue4709_valid endpointPass4708_4
private theorem n4708_0_0j10 : SpanFeatureComponent (atomOwner ⟨4708,by decide⟩) 127 (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4708_valid endpointValue4709_valid endpointPass4708_10
theorem atomReplay4708 : Numerics.SpanFeatureBounds (atomOwner ⟨4708,by decide⟩) (atomSpan ⟨4708,by decide⟩) (atomLeft ⟨4708,by decide⟩) (atomRight ⟨4708,by decide⟩) := by
  have hs : atomSpan ⟨4708,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4708,by decide⟩ = (⟨723327347,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4708,by decide⟩ = (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4708_0_0j0
  · exact n4708_0_0j1
  · exact n4708_0_0j2
  · exact n4708_0_0j3
  · exact n4708_0_0j4
  · exact n4708_0_0j5
  · exact n4708_0_0j6
  · exact n4708_0_0j7
  · exact n4708_0_0j8
  · exact n4708_0_0j9
  · exact n4708_0_0j10
private theorem n4709_0_0j0 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t0
private theorem n4709_0_0j1 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t1
private theorem n4709_0_0j2 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t2
private theorem n4709_0_0j3 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t3
private theorem n4709_0_0j5 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t5
private theorem n4709_0_0j6 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4709_0_0v (fun _ => activeSpan127) n4709_0_0t6
private theorem n4709_0_0j7 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t7
private theorem n4709_0_0j8 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t8
private theorem n4709_0_0j9 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4709_0_0v (by simp) n4709_0_0t9
private theorem n4709_0_0j4 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4709_valid endpointValue4710_valid endpointPass4709_4
private theorem n4709_0_0j10 : SpanFeatureComponent (atomOwner ⟨4709,by decide⟩) 127 (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) (⟨16744141,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4709_valid endpointValue4710_valid endpointPass4709_10
theorem atomReplay4709 : Numerics.SpanFeatureBounds (atomOwner ⟨4709,by decide⟩) (atomSpan ⟨4709,by decide⟩) (atomLeft ⟨4709,by decide⟩) (atomRight ⟨4709,by decide⟩) := by
  have hs : atomSpan ⟨4709,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4709,by decide⟩ = (⟨28933485157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4709,by decide⟩ = (⟨16744141,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4709_0_0j0
  · exact n4709_0_0j1
  · exact n4709_0_0j2
  · exact n4709_0_0j3
  · exact n4709_0_0j4
  · exact n4709_0_0j5
  · exact n4709_0_0j6
  · exact n4709_0_0j7
  · exact n4709_0_0j8
  · exact n4709_0_0j9
  · exact n4709_0_0j10
private theorem n4710_0_0j0 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t0
private theorem n4710_0_0j1 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t1
private theorem n4710_0_0j2 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t2
private theorem n4710_0_0j3 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t3
private theorem n4710_0_0j5 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t5
private theorem n4710_0_0j6 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4710_0_0v (fun _ => activeSpan127) n4710_0_0t6
private theorem n4710_0_0j7 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t7
private theorem n4710_0_0j8 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t8
private theorem n4710_0_0j9 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4710_0_0v (by simp) n4710_0_0t9
private theorem n4710_0_0j4 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4710_valid endpointValue4711_valid endpointPass4710_4
private theorem n4710_0_0j10 : SpanFeatureComponent (atomOwner ⟨4710,by decide⟩) 127 (⟨16744141,26214400,by decide,by decide⟩ : ℚ) (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4710_valid endpointValue4711_valid endpointPass4710_10
theorem atomReplay4710 : Numerics.SpanFeatureBounds (atomOwner ⟨4710,by decide⟩) (atomSpan ⟨4710,by decide⟩) (atomLeft ⟨4710,by decide⟩) (atomRight ⟨4710,by decide⟩) := by
  have hs : atomSpan ⟨4710,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4710,by decide⟩ = (⟨16744141,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4710,by decide⟩ = (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4710_0_0j0
  · exact n4710_0_0j1
  · exact n4710_0_0j2
  · exact n4710_0_0j3
  · exact n4710_0_0j4
  · exact n4710_0_0j5
  · exact n4710_0_0j6
  · exact n4710_0_0j7
  · exact n4710_0_0j8
  · exact n4710_0_0j9
  · exact n4710_0_0j10
private theorem n4711_0_0j0 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t0
private theorem n4711_0_0j1 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t1
private theorem n4711_0_0j2 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t2
private theorem n4711_0_0j3 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t3
private theorem n4711_0_0j5 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t5
private theorem n4711_0_0j6 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4711_0_0v (fun _ => activeSpan127) n4711_0_0t6
private theorem n4711_0_0j7 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t7
private theorem n4711_0_0j8 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t8
private theorem n4711_0_0j9 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4711_0_0v (by simp) n4711_0_0t9
private theorem n4711_0_0j4 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4711_valid endpointValue4712_valid endpointPass4711_4
private theorem n4711_0_0j10 : SpanFeatureComponent (atomOwner ⟨4711,by decide⟩) 127 (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4711_valid endpointValue4712_valid endpointPass4711_10
theorem atomReplay4711 : Numerics.SpanFeatureBounds (atomOwner ⟨4711,by decide⟩) (atomSpan ⟨4711,by decide⟩) (atomLeft ⟨4711,by decide⟩) (atomRight ⟨4711,by decide⟩) := by
  have hs : atomSpan ⟨4711,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4711,by decide⟩ = (⟨28934265347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4711,by decide⟩ = (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4711_0_0j0
  · exact n4711_0_0j1
  · exact n4711_0_0j2
  · exact n4711_0_0j3
  · exact n4711_0_0j4
  · exact n4711_0_0j5
  · exact n4711_0_0j6
  · exact n4711_0_0j7
  · exact n4711_0_0j8
  · exact n4711_0_0j9
  · exact n4711_0_0j10
private theorem n4712_0_0j0 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t0
private theorem n4712_0_0j1 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t1
private theorem n4712_0_0j2 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t2
private theorem n4712_0_0j3 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t3
private theorem n4712_0_0j5 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t5
private theorem n4712_0_0j6 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4712_0_0v (fun _ => activeSpan127) n4712_0_0t6
private theorem n4712_0_0j7 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t7
private theorem n4712_0_0j8 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t8
private theorem n4712_0_0j9 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4712_0_0v (by simp) n4712_0_0t9
private theorem n4712_0_0j4 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4712_valid endpointValue4713_valid endpointPass4712_4
private theorem n4712_0_0j10 : SpanFeatureComponent (atomOwner ⟨4712,by decide⟩) 127 (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) (⟨214333647,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4712_valid endpointValue4713_valid endpointPass4712_10
theorem atomReplay4712 : Numerics.SpanFeatureBounds (atomOwner ⟨4712,by decide⟩) (atomSpan ⟨4712,by decide⟩) (atomLeft ⟨4712,by decide⟩) (atomRight ⟨4712,by decide⟩) := by
  have hs : atomSpan ⟨4712,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4712,by decide⟩ = (⟨3616831781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4712,by decide⟩ = (⟨214333647,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4712_0_0j0
  · exact n4712_0_0j1
  · exact n4712_0_0j2
  · exact n4712_0_0j3
  · exact n4712_0_0j4
  · exact n4712_0_0j5
  · exact n4712_0_0j6
  · exact n4712_0_0j7
  · exact n4712_0_0j8
  · exact n4712_0_0j9
  · exact n4712_0_0j10
private theorem n4713_0_0j0 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t0
private theorem n4713_0_0j1 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t1
private theorem n4713_0_0j2 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t2
private theorem n4713_0_0j3 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t3
private theorem n4713_0_0j5 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t5
private theorem n4713_0_0j6 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4713_0_0v (fun _ => activeSpan127) n4713_0_0t6
private theorem n4713_0_0j7 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t7
private theorem n4713_0_0j8 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t8
private theorem n4713_0_0j9 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4713_0_0v (by simp) n4713_0_0t9
private theorem n4713_0_0j4 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4713_valid endpointValue4714_valid endpointPass4713_4
private theorem n4713_0_0j10 : SpanFeatureComponent (atomOwner ⟨4713,by decide⟩) 127 (⟨214333647,335544320,by decide,by decide⟩ : ℚ) (⟨56514511,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4713_valid endpointValue4714_valid endpointPass4713_10
theorem atomReplay4713 : Numerics.SpanFeatureBounds (atomOwner ⟨4713,by decide⟩) (atomSpan ⟨4713,by decide⟩) (atomLeft ⟨4713,by decide⟩) (atomRight ⟨4713,by decide⟩) := by
  have hs : atomSpan ⟨4713,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4713,by decide⟩ = (⟨214333647,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4713,by decide⟩ = (⟨56514511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4713_0_0j0
  · exact n4713_0_0j1
  · exact n4713_0_0j2
  · exact n4713_0_0j3
  · exact n4713_0_0j4
  · exact n4713_0_0j5
  · exact n4713_0_0j6
  · exact n4713_0_0j7
  · exact n4713_0_0j8
  · exact n4713_0_0j9
  · exact n4713_0_0j10
private theorem n4714_0_0j0 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t0
private theorem n4714_0_0j1 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t1
private theorem n4714_0_0j2 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t2
private theorem n4714_0_0j3 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t3
private theorem n4714_0_0j5 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t5
private theorem n4714_0_0j6 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4714_0_0v (fun _ => activeSpan127) n4714_0_0t6
private theorem n4714_0_0j7 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t7
private theorem n4714_0_0j8 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t8
private theorem n4714_0_0j9 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4714_0_0v (by simp) n4714_0_0t9
private theorem n4714_0_0j4 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4714_valid endpointValue4715_valid endpointPass4714_4
private theorem n4714_0_0j10 : SpanFeatureComponent (atomOwner ⟨4714,by decide⟩) 127 (⟨56514511,88473600,by decide,by decide⟩ : ℚ) (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4714_valid endpointValue4715_valid endpointPass4714_10
theorem atomReplay4714 : Numerics.SpanFeatureBounds (atomOwner ⟨4714,by decide⟩) (atomSpan ⟨4714,by decide⟩) (atomLeft ⟨4714,by decide⟩) (atomRight ⟨4714,by decide⟩) := by
  have hs : atomSpan ⟨4714,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4714,by decide⟩ = (⟨56514511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4714,by decide⟩ = (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4714_0_0j0
  · exact n4714_0_0j1
  · exact n4714_0_0j2
  · exact n4714_0_0j3
  · exact n4714_0_0j4
  · exact n4714_0_0j5
  · exact n4714_0_0j6
  · exact n4714_0_0j7
  · exact n4714_0_0j8
  · exact n4714_0_0j9
  · exact n4714_0_0j10
private theorem n4715_0_0j0 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t0
private theorem n4715_0_0j1 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t1
private theorem n4715_0_0j2 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t2
private theorem n4715_0_0j3 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t3
private theorem n4715_0_0j5 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t5
private theorem n4715_0_0j6 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4715_0_0v (fun _ => activeSpan127) n4715_0_0t6
private theorem n4715_0_0j7 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t7
private theorem n4715_0_0j8 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t8
private theorem n4715_0_0j9 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4715_0_0v (by simp) n4715_0_0t9
private theorem n4715_0_0j4 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4715_valid endpointValue4716_valid endpointPass4715_4
private theorem n4715_0_0j10 : SpanFeatureComponent (atomOwner ⟨4715,by decide⟩) 127 (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) (⟨133963897,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4715_valid endpointValue4716_valid endpointPass4715_10
theorem atomReplay4715 : Numerics.SpanFeatureBounds (atomOwner ⟨4715,by decide⟩) (atomSpan ⟨4715,by decide⟩) (atomLeft ⟨4715,by decide⟩) (atomRight ⟨4715,by decide⟩) := by
  have hs : atomSpan ⟨4715,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4715,by decide⟩ = (⟨28935816103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4715,by decide⟩ = (⟨133963897,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4715_0_0j0
  · exact n4715_0_0j1
  · exact n4715_0_0j2
  · exact n4715_0_0j3
  · exact n4715_0_0j4
  · exact n4715_0_0j5
  · exact n4715_0_0j6
  · exact n4715_0_0j7
  · exact n4715_0_0j8
  · exact n4715_0_0j9
  · exact n4715_0_0j10
private theorem n4716_0_0j0 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t0
private theorem n4716_0_0j1 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t1
private theorem n4716_0_0j2 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t2
private theorem n4716_0_0j3 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t3
private theorem n4716_0_0j5 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t5
private theorem n4716_0_0j6 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4716_0_0v (fun _ => activeSpan127) n4716_0_0t6
private theorem n4716_0_0j7 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t7
private theorem n4716_0_0j8 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t8
private theorem n4716_0_0j9 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4716_0_0v (by simp) n4716_0_0t9
private theorem n4716_0_0j4 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4716_valid endpointValue4717_valid endpointPass4716_4
private theorem n4716_0_0j10 : SpanFeatureComponent (atomOwner ⟨4716,by decide⟩) 127 (⟨133963897,209715200,by decide,by decide⟩ : ℚ) (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4716_valid endpointValue4717_valid endpointPass4716_10
theorem atomReplay4716 : Numerics.SpanFeatureBounds (atomOwner ⟨4716,by decide⟩) (atomSpan ⟨4716,by decide⟩) (atomLeft ⟨4716,by decide⟩) (atomRight ⟨4716,by decide⟩) := by
  have hs : atomSpan ⟨4716,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4716,by decide⟩ = (⟨133963897,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4716,by decide⟩ = (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4716_0_0j0
  · exact n4716_0_0j1
  · exact n4716_0_0j2
  · exact n4716_0_0j3
  · exact n4716_0_0j4
  · exact n4716_0_0j5
  · exact n4716_0_0j6
  · exact n4716_0_0j7
  · exact n4716_0_0j8
  · exact n4716_0_0j9
  · exact n4716_0_0j10
private theorem n4717_0_0j0 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t0
private theorem n4717_0_0j1 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t1
private theorem n4717_0_0j2 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t2
private theorem n4717_0_0j3 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t3
private theorem n4717_0_0j5 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t5
private theorem n4717_0_0j6 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4717_0_0v (fun _ => activeSpan127) n4717_0_0t6
private theorem n4717_0_0j7 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t7
private theorem n4717_0_0j8 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t8
private theorem n4717_0_0j9 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4717_0_0v (by simp) n4717_0_0t9
private theorem n4717_0_0j4 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4717_valid endpointValue4718_valid endpointPass4717_4
private theorem n4717_0_0j10 : SpanFeatureComponent (atomOwner ⟨4717,by decide⟩) 127 (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) (⟨90428033,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4717_valid endpointValue4718_valid endpointPass4717_10
theorem atomReplay4717 : Numerics.SpanFeatureBounds (atomOwner ⟨4717,by decide⟩) (atomSpan ⟨4717,by decide⟩) (atomLeft ⟨4717,by decide⟩) (atomRight ⟨4717,by decide⟩) := by
  have hs : atomSpan ⟨4717,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4717,by decide⟩ = (⟨28936586573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4717,by decide⟩ = (⟨90428033,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4717_0_0j0
  · exact n4717_0_0j1
  · exact n4717_0_0j2
  · exact n4717_0_0j3
  · exact n4717_0_0j4
  · exact n4717_0_0j5
  · exact n4717_0_0j6
  · exact n4717_0_0j7
  · exact n4717_0_0j8
  · exact n4717_0_0j9
  · exact n4717_0_0j10
private theorem n4718_0_0j0 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t0
private theorem n4718_0_0j1 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t1
private theorem n4718_0_0j2 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t2
private theorem n4718_0_0j3 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t3
private theorem n4718_0_0j5 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t5
private theorem n4718_0_0j6 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4718_0_0v (fun _ => activeSpan127) n4718_0_0t6
private theorem n4718_0_0j7 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t7
private theorem n4718_0_0j8 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t8
private theorem n4718_0_0j9 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4718_0_0v (by simp) n4718_0_0t9
private theorem n4718_0_0j4 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4718_valid endpointValue4719_valid endpointPass4718_4
private theorem n4718_0_0j10 : SpanFeatureComponent (atomOwner ⟨4718,by decide⟩) 127 (⟨90428033,141557760,by decide,by decide⟩ : ℚ) (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4718_valid endpointValue4719_valid endpointPass4718_10
theorem atomReplay4718 : Numerics.SpanFeatureBounds (atomOwner ⟨4718,by decide⟩) (atomSpan ⟨4718,by decide⟩) (atomLeft ⟨4718,by decide⟩) (atomRight ⟨4718,by decide⟩) := by
  have hs : atomSpan ⟨4718,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4718,by decide⟩ = (⟨90428033,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4718,by decide⟩ = (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4718_0_0j0
  · exact n4718_0_0j1
  · exact n4718_0_0j2
  · exact n4718_0_0j3
  · exact n4718_0_0j4
  · exact n4718_0_0j5
  · exact n4718_0_0j6
  · exact n4718_0_0j7
  · exact n4718_0_0j8
  · exact n4718_0_0j9
  · exact n4718_0_0j10
private theorem n4719_0_0j0 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t0
private theorem n4719_0_0j1 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t1
private theorem n4719_0_0j2 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t2
private theorem n4719_0_0j3 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t3
private theorem n4719_0_0j5 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t5
private theorem n4719_0_0j6 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4719_0_0v (fun _ => activeSpan127) n4719_0_0t6
private theorem n4719_0_0j7 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t7
private theorem n4719_0_0j8 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t8
private theorem n4719_0_0j9 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4719_0_0v (by simp) n4719_0_0t9
private theorem n4719_0_0j4 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4719_valid endpointValue4720_valid endpointPass4719_4
private theorem n4719_0_0j10 : SpanFeatureComponent (atomOwner ⟨4719,by decide⟩) 127 (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4719_valid endpointValue4720_valid endpointPass4719_10
theorem atomReplay4719 : Numerics.SpanFeatureBounds (atomOwner ⟨4719,by decide⟩) (atomSpan ⟨4719,by decide⟩) (atomLeft ⟨4719,by decide⟩) (atomRight ⟨4719,by decide⟩) := by
  have hs : atomSpan ⟨4719,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4719,by decide⟩ = (⟨1071753841,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4719,by decide⟩ = (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4719_0_0j0
  · exact n4719_0_0j1
  · exact n4719_0_0j2
  · exact n4719_0_0j3
  · exact n4719_0_0j4
  · exact n4719_0_0j5
  · exact n4719_0_0j6
  · exact n4719_0_0j7
  · exact n4719_0_0j8
  · exact n4719_0_0j9
  · exact n4719_0_0j10
private theorem n4720_0_0j0 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t0
private theorem n4720_0_0j1 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t1
private theorem n4720_0_0j2 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t2
private theorem n4720_0_0j3 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t3
private theorem n4720_0_0j5 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t5
private theorem n4720_0_0j6 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4720_0_0v (fun _ => activeSpan127) n4720_0_0t6
private theorem n4720_0_0j7 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t7
private theorem n4720_0_0j8 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t8
private theorem n4720_0_0j9 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4720_0_0v (by simp) n4720_0_0t9
private theorem n4720_0_0j4 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4720_valid endpointValue4721_valid endpointPass4720_4
private theorem n4720_0_0j10 : SpanFeatureComponent (atomOwner ⟨4720,by decide⟩) 127 (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4720_valid endpointValue4721_valid endpointPass4720_10
theorem atomReplay4720 : Numerics.SpanFeatureBounds (atomOwner ⟨4720,by decide⟩) (atomSpan ⟨4720,by decide⟩) (atomLeft ⟨4720,by decide⟩) (atomRight ⟨4720,by decide⟩) := by
  have hs : atomSpan ⟨4720,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4720,by decide⟩ = (⟨3617217001,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4720,by decide⟩ = (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4720_0_0j0
  · exact n4720_0_0j1
  · exact n4720_0_0j2
  · exact n4720_0_0j3
  · exact n4720_0_0j4
  · exact n4720_0_0j5
  · exact n4720_0_0j6
  · exact n4720_0_0j7
  · exact n4720_0_0j8
  · exact n4720_0_0j9
  · exact n4720_0_0j10
private theorem n4721_0_0j0 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t0
private theorem n4721_0_0j1 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t1
private theorem n4721_0_0j2 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t2
private theorem n4721_0_0j3 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t3
private theorem n4721_0_0j5 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t5
private theorem n4721_0_0j6 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4721_0_0v (fun _ => activeSpan127) n4721_0_0t6
private theorem n4721_0_0j7 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t7
private theorem n4721_0_0j8 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t8
private theorem n4721_0_0j9 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4721_0_0v (by simp) n4721_0_0t9
private theorem n4721_0_0j4 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4721_valid endpointValue4722_valid endpointPass4721_4
private theorem n4721_0_0j10 : SpanFeatureComponent (atomOwner ⟨4721,by decide⟩) 127 (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) (⟨261669,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4721_valid endpointValue4722_valid endpointPass4721_10
theorem atomReplay4721 : Numerics.SpanFeatureBounds (atomOwner ⟨4721,by decide⟩) (atomSpan ⟨4721,by decide⟩) (atomLeft ⟨4721,by decide⟩) (atomRight ⟨4721,by decide⟩) := by
  have hs : atomSpan ⟨4721,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4721,by decide⟩ = (⟨28938117457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4721,by decide⟩ = (⟨261669,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4721_0_0j0
  · exact n4721_0_0j1
  · exact n4721_0_0j2
  · exact n4721_0_0j3
  · exact n4721_0_0j4
  · exact n4721_0_0j5
  · exact n4721_0_0j6
  · exact n4721_0_0j7
  · exact n4721_0_0j8
  · exact n4721_0_0j9
  · exact n4721_0_0j10
private theorem n4722_0_0j0 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t0
private theorem n4722_0_0j1 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t1
private theorem n4722_0_0j2 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t2
private theorem n4722_0_0j3 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t3
private theorem n4722_0_0j5 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t5
private theorem n4722_0_0j6 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4722_0_0v (fun _ => activeSpan127) n4722_0_0t6
private theorem n4722_0_0j7 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t7
private theorem n4722_0_0j8 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t8
private theorem n4722_0_0j9 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4722_0_0v (by simp) n4722_0_0t9
private theorem n4722_0_0j4 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4722_valid endpointValue4723_valid endpointPass4722_4
private theorem n4722_0_0j10 : SpanFeatureComponent (atomOwner ⟨4722,by decide⟩) 127 (⟨261669,409600,by decide,by decide⟩ : ℚ) (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4722_valid endpointValue4723_valid endpointPass4722_10
theorem atomReplay4722 : Numerics.SpanFeatureBounds (atomOwner ⟨4722,by decide⟩) (atomSpan ⟨4722,by decide⟩) (atomLeft ⟨4722,by decide⟩) (atomRight ⟨4722,by decide⟩) := by
  have hs : atomSpan ⟨4722,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4722,by decide⟩ = (⟨261669,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4722,by decide⟩ = (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4722_0_0j0
  · exact n4722_0_0j1
  · exact n4722_0_0j2
  · exact n4722_0_0j3
  · exact n4722_0_0j4
  · exact n4722_0_0j5
  · exact n4722_0_0j6
  · exact n4722_0_0j7
  · exact n4722_0_0j8
  · exact n4722_0_0j9
  · exact n4722_0_0j10
private theorem n4723_0_0j0 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t0
private theorem n4723_0_0j1 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t1
private theorem n4723_0_0j2 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t2
private theorem n4723_0_0j3 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t3
private theorem n4723_0_0j5 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t5
private theorem n4723_0_0j6 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4723_0_0v (fun _ => activeSpan127) n4723_0_0t6
private theorem n4723_0_0j7 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t7
private theorem n4723_0_0j8 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t8
private theorem n4723_0_0j9 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4723_0_0v (by simp) n4723_0_0t9
private theorem n4723_0_0j4 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4723_valid endpointValue4724_valid endpointPass4723_4
private theorem n4723_0_0j10 : SpanFeatureComponent (atomOwner ⟨4723,by decide⟩) 127 (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4723_valid endpointValue4724_valid endpointPass4723_10
theorem atomReplay4723 : Numerics.SpanFeatureBounds (atomOwner ⟨4723,by decide⟩) (atomSpan ⟨4723,by decide⟩) (atomLeft ⟨4723,by decide⟩) (atomRight ⟨4723,by decide⟩) := by
  have hs : atomSpan ⟨4723,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4723,by decide⟩ = (⟨1157555111,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4723,by decide⟩ = (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4723_0_0j0
  · exact n4723_0_0j1
  · exact n4723_0_0j2
  · exact n4723_0_0j3
  · exact n4723_0_0j4
  · exact n4723_0_0j5
  · exact n4723_0_0j6
  · exact n4723_0_0j7
  · exact n4723_0_0j8
  · exact n4723_0_0j9
  · exact n4723_0_0j10
private theorem n4724_0_0j0 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t0
private theorem n4724_0_0j1 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t1
private theorem n4724_0_0j2 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t2
private theorem n4724_0_0j3 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t3
private theorem n4724_0_0j5 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t5
private theorem n4724_0_0j6 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4724_0_0v (fun _ => activeSpan127) n4724_0_0t6
private theorem n4724_0_0j7 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t7
private theorem n4724_0_0j8 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t8
private theorem n4724_0_0j9 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4724_0_0v (by simp) n4724_0_0t9
private theorem n4724_0_0j4 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4724_valid endpointValue4725_valid endpointPass4724_4
private theorem n4724_0_0j10 : SpanFeatureComponent (atomOwner ⟨4724,by decide⟩) 127 (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4724_valid endpointValue4725_valid endpointPass4724_10
theorem atomReplay4724 : Numerics.SpanFeatureBounds (atomOwner ⟨4724,by decide⟩) (atomSpan ⟨4724,by decide⟩) (atomLeft ⟨4724,by decide⟩) (atomRight ⟨4724,by decide⟩) := by
  have hs : atomSpan ⟨4724,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4724,by decide⟩ = (⟨3617407079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4724,by decide⟩ = (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4724_0_0j0
  · exact n4724_0_0j1
  · exact n4724_0_0j2
  · exact n4724_0_0j3
  · exact n4724_0_0j4
  · exact n4724_0_0j5
  · exact n4724_0_0j6
  · exact n4724_0_0j7
  · exact n4724_0_0j8
  · exact n4724_0_0j9
  · exact n4724_0_0j10
private theorem n4725_0_0j0 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t0
private theorem n4725_0_0j1 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t1
private theorem n4725_0_0j2 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t2
private theorem n4725_0_0j3 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t3
private theorem n4725_0_0j5 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t5
private theorem n4725_0_0j6 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4725_0_0v (fun _ => activeSpan127) n4725_0_0t6
private theorem n4725_0_0j7 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t7
private theorem n4725_0_0j8 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t8
private theorem n4725_0_0j9 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4725_0_0v (by simp) n4725_0_0t9
private theorem n4725_0_0j4 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4725_valid endpointValue4726_valid endpointPass4725_4
private theorem n4725_0_0j10 : SpanFeatureComponent (atomOwner ⟨4725,by decide⟩) 127 (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) (⟨452187683,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4725_valid endpointValue4726_valid endpointPass4725_10
theorem atomReplay4725 : Numerics.SpanFeatureBounds (atomOwner ⟨4725,by decide⟩) (atomSpan ⟨4725,by decide⟩) (atomLeft ⟨4725,by decide⟩) (atomRight ⟨4725,by decide⟩) := by
  have hs : atomSpan ⟨4725,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4725,by decide⟩ = (⟨1071838319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4725,by decide⟩ = (⟨452187683,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4725_0_0j0
  · exact n4725_0_0j1
  · exact n4725_0_0j2
  · exact n4725_0_0j3
  · exact n4725_0_0j4
  · exact n4725_0_0j5
  · exact n4725_0_0j6
  · exact n4725_0_0j7
  · exact n4725_0_0j8
  · exact n4725_0_0j9
  · exact n4725_0_0j10
private theorem n4726_0_0j0 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t0
private theorem n4726_0_0j1 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t1
private theorem n4726_0_0j2 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t2
private theorem n4726_0_0j3 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t3
private theorem n4726_0_0j5 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t5
private theorem n4726_0_0j6 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4726_0_0v (fun _ => activeSpan127) n4726_0_0t6
private theorem n4726_0_0j7 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t7
private theorem n4726_0_0j8 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t8
private theorem n4726_0_0j9 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4726_0_0v (by simp) n4726_0_0t9
private theorem n4726_0_0j4 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4726_valid endpointValue4727_valid endpointPass4726_4
private theorem n4726_0_0j10 : SpanFeatureComponent (atomOwner ⟨4726,by decide⟩) 127 (⟨452187683,707788800,by decide,by decide⟩ : ℚ) (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4726_valid endpointValue4727_valid endpointPass4726_10
theorem atomReplay4726 : Numerics.SpanFeatureBounds (atomOwner ⟨4726,by decide⟩) (atomSpan ⟨4726,by decide⟩) (atomLeft ⟨4726,by decide⟩) (atomRight ⟨4726,by decide⟩) := by
  have hs : atomSpan ⟨4726,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4726,by decide⟩ = (⟨452187683,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4726,by decide⟩ = (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4726_0_0j0
  · exact n4726_0_0j1
  · exact n4726_0_0j2
  · exact n4726_0_0j3
  · exact n4726_0_0j4
  · exact n4726_0_0j5
  · exact n4726_0_0j6
  · exact n4726_0_0j7
  · exact n4726_0_0j8
  · exact n4726_0_0j9
  · exact n4726_0_0j10
private theorem n4727_0_0j0 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t0
private theorem n4727_0_0j1 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t1
private theorem n4727_0_0j2 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t2
private theorem n4727_0_0j3 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t3
private theorem n4727_0_0j5 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t5
private theorem n4727_0_0j6 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4727_0_0v (fun _ => activeSpan127) n4727_0_0t6
private theorem n4727_0_0j7 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t7
private theorem n4727_0_0j8 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t8
private theorem n4727_0_0j9 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4727_0_0v (by simp) n4727_0_0t9
private theorem n4727_0_0j4 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4727_valid endpointValue4728_valid endpointPass4727_4
private theorem n4727_0_0j10 : SpanFeatureComponent (atomOwner ⟨4727,by decide⟩) 127 (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) (⟨26797003,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4727_valid endpointValue4728_valid endpointPass4727_10
theorem atomReplay4727 : Numerics.SpanFeatureBounds (atomOwner ⟨4727,by decide⟩) (atomSpan ⟨4727,by decide⟩) (atomLeft ⟨4727,by decide⟩) (atomRight ⟨4727,by decide⟩) := by
  have hs : atomSpan ⟨4727,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4727,by decide⟩ = (⟨28940387923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4727,by decide⟩ = (⟨26797003,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4727_0_0j0
  · exact n4727_0_0j1
  · exact n4727_0_0j2
  · exact n4727_0_0j3
  · exact n4727_0_0j4
  · exact n4727_0_0j5
  · exact n4727_0_0j6
  · exact n4727_0_0j7
  · exact n4727_0_0j8
  · exact n4727_0_0j9
  · exact n4727_0_0j10
private theorem n4728_0_0j0 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t0
private theorem n4728_0_0j1 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t1
private theorem n4728_0_0j2 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t2
private theorem n4728_0_0j3 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t3
private theorem n4728_0_0j5 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t5
private theorem n4728_0_0j6 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4728_0_0v (fun _ => activeSpan127) n4728_0_0t6
private theorem n4728_0_0j7 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t7
private theorem n4728_0_0j8 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t8
private theorem n4728_0_0j9 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4728_0_0v (by simp) n4728_0_0t9
private theorem n4728_0_0j4 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4728_valid endpointValue4729_valid endpointPass4728_4
private theorem n4728_0_0j10 : SpanFeatureComponent (atomOwner ⟨4728,by decide⟩) 127 (⟨26797003,41943040,by decide,by decide⟩ : ℚ) (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4728_valid endpointValue4729_valid endpointPass4728_10
theorem atomReplay4728 : Numerics.SpanFeatureBounds (atomOwner ⟨4728,by decide⟩) (atomSpan ⟨4728,by decide⟩) (atomLeft ⟨4728,by decide⟩) (atomRight ⟨4728,by decide⟩) := by
  have hs : atomSpan ⟨4728,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4728,by decide⟩ = (⟨26797003,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4728,by decide⟩ = (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4728_0_0j0
  · exact n4728_0_0j1
  · exact n4728_0_0j2
  · exact n4728_0_0j3
  · exact n4728_0_0j4
  · exact n4728_0_0j5
  · exact n4728_0_0j6
  · exact n4728_0_0j7
  · exact n4728_0_0j8
  · exact n4728_0_0j9
  · exact n4728_0_0j10
private theorem n4729_0_0j0 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t0
private theorem n4729_0_0j1 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t1
private theorem n4729_0_0j2 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t2
private theorem n4729_0_0j3 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t3
private theorem n4729_0_0j5 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t5
private theorem n4729_0_0j6 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4729_0_0v (fun _ => activeSpan127) n4729_0_0t6
private theorem n4729_0_0j7 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t7
private theorem n4729_0_0j8 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t8
private theorem n4729_0_0j9 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4729_0_0v (by simp) n4729_0_0t9
private theorem n4729_0_0j4 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4729_valid endpointValue4730_valid endpointPass4729_4
private theorem n4729_0_0j10 : SpanFeatureComponent (atomOwner ⟨4729,by decide⟩) 127 (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) (⟨56526389,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4729_valid endpointValue4730_valid endpointPass4729_10
theorem atomReplay4729 : Numerics.SpanFeatureBounds (atomOwner ⟨4729,by decide⟩) (atomSpan ⟨4729,by decide⟩) (atomLeft ⟨4729,by decide⟩) (atomRight ⟨4729,by decide⟩) := by
  have hs : atomSpan ⟨4729,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4729,by decide⟩ = (⟨28941137657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4729,by decide⟩ = (⟨56526389,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4729_0_0j0
  · exact n4729_0_0j1
  · exact n4729_0_0j2
  · exact n4729_0_0j3
  · exact n4729_0_0j4
  · exact n4729_0_0j5
  · exact n4729_0_0j6
  · exact n4729_0_0j7
  · exact n4729_0_0j8
  · exact n4729_0_0j9
  · exact n4729_0_0j10
private theorem n4730_0_0j0 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t0
private theorem n4730_0_0j1 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t1
private theorem n4730_0_0j2 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t2
private theorem n4730_0_0j3 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t3
private theorem n4730_0_0j5 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t5
private theorem n4730_0_0j6 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4730_0_0v (fun _ => activeSpan127) n4730_0_0t6
private theorem n4730_0_0j7 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t7
private theorem n4730_0_0j8 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t8
private theorem n4730_0_0j9 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4730_0_0v (by simp) n4730_0_0t9
private theorem n4730_0_0j4 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4730_valid endpointValue4731_valid endpointPass4730_4
private theorem n4730_0_0j10 : SpanFeatureComponent (atomOwner ⟨4730,by decide⟩) 127 (⟨56526389,88473600,by decide,by decide⟩ : ℚ) (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4730_valid endpointValue4731_valid endpointPass4730_10
theorem atomReplay4730 : Numerics.SpanFeatureBounds (atomOwner ⟨4730,by decide⟩) (atomSpan ⟨4730,by decide⟩) (atomLeft ⟨4730,by decide⟩) (atomRight ⟨4730,by decide⟩) := by
  have hs : atomSpan ⟨4730,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4730,by decide⟩ = (⟨56526389,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4730,by decide⟩ = (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4730_0_0j0
  · exact n4730_0_0j1
  · exact n4730_0_0j2
  · exact n4730_0_0j3
  · exact n4730_0_0j4
  · exact n4730_0_0j5
  · exact n4730_0_0j6
  · exact n4730_0_0j7
  · exact n4730_0_0j8
  · exact n4730_0_0j9
  · exact n4730_0_0j10
private theorem n4731_0_0j0 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t0
private theorem n4731_0_0j1 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t1
private theorem n4731_0_0j2 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t2
private theorem n4731_0_0j3 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t3
private theorem n4731_0_0j5 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t5
private theorem n4731_0_0j6 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4731_0_0v (fun _ => activeSpan127) n4731_0_0t6
private theorem n4731_0_0j7 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t7
private theorem n4731_0_0j8 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t8
private theorem n4731_0_0j9 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4731_0_0v (by simp) n4731_0_0t9
private theorem n4731_0_0j4 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4731_valid endpointValue4732_valid endpointPass4731_4
private theorem n4731_0_0j10 : SpanFeatureComponent (atomOwner ⟨4731,by decide⟩) 127 (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4731_valid endpointValue4732_valid endpointPass4731_10
theorem atomReplay4731 : Numerics.SpanFeatureBounds (atomOwner ⟨4731,by decide⟩) (atomSpan ⟨4731,by decide⟩) (atomLeft ⟨4731,by decide⟩) (atomRight ⟨4731,by decide⟩) := by
  have hs : atomSpan ⟨4731,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4731,by decide⟩ = (⟨1071921621,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4731,by decide⟩ = (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4731_0_0j0
  · exact n4731_0_0j1
  · exact n4731_0_0j2
  · exact n4731_0_0j3
  · exact n4731_0_0j4
  · exact n4731_0_0j5
  · exact n4731_0_0j6
  · exact n4731_0_0j7
  · exact n4731_0_0j8
  · exact n4731_0_0j9
  · exact n4731_0_0j10
private theorem n4732_0_0j0 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t0
private theorem n4732_0_0j1 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t1
private theorem n4732_0_0j2 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t2
private theorem n4732_0_0j3 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t3
private theorem n4732_0_0j5 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t5
private theorem n4732_0_0j6 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4732_0_0v (fun _ => activeSpan127) n4732_0_0t6
private theorem n4732_0_0j7 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t7
private theorem n4732_0_0j8 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t8
private theorem n4732_0_0j9 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4732_0_0v (by simp) n4732_0_0t9
private theorem n4732_0_0j4 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4732_valid endpointValue4733_valid endpointPass4732_4
private theorem n4732_0_0j10 : SpanFeatureComponent (atomOwner ⟨4732,by decide⟩) 127 (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4732_valid endpointValue4733_valid endpointPass4732_10
theorem atomReplay4732 : Numerics.SpanFeatureBounds (atomOwner ⟨4732,by decide⟩) (atomSpan ⟨4732,by decide⟩) (atomLeft ⟨4732,by decide⟩) (atomRight ⟨4732,by decide⟩) := by
  have hs : atomSpan ⟨4732,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4732,by decide⟩ = (⟨3617781931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4732,by decide⟩ = (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4732_0_0j0
  · exact n4732_0_0j1
  · exact n4732_0_0j2
  · exact n4732_0_0j3
  · exact n4732_0_0j4
  · exact n4732_0_0j5
  · exact n4732_0_0j6
  · exact n4732_0_0j7
  · exact n4732_0_0j8
  · exact n4732_0_0j9
  · exact n4732_0_0j10
private theorem n4733_0_0j0 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t0
private theorem n4733_0_0j1 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t1
private theorem n4733_0_0j2 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t2
private theorem n4733_0_0j3 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t3
private theorem n4733_0_0j5 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t5
private theorem n4733_0_0j6 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4733_0_0v (fun _ => activeSpan127) n4733_0_0t6
private theorem n4733_0_0j7 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t7
private theorem n4733_0_0j8 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t8
private theorem n4733_0_0j9 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4733_0_0v (by simp) n4733_0_0t9
private theorem n4733_0_0j4 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4733_valid endpointValue4734_valid endpointPass4733_4
private theorem n4733_0_0j10 : SpanFeatureComponent (atomOwner ⟨4733,by decide⟩) 127 (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) (⟨16749419,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4733_valid endpointValue4734_valid endpointPass4733_10
theorem atomReplay4733 : Numerics.SpanFeatureBounds (atomOwner ⟨4733,by decide⟩) (atomSpan ⟨4733,by decide⟩) (atomLeft ⟨4733,by decide⟩) (atomRight ⟨4733,by decide⟩) := by
  have hs : atomSpan ⟨4733,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4733,by decide⟩ = (⟨5788525241,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4733,by decide⟩ = (⟨16749419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4733_0_0j0
  · exact n4733_0_0j1
  · exact n4733_0_0j2
  · exact n4733_0_0j3
  · exact n4733_0_0j4
  · exact n4733_0_0j5
  · exact n4733_0_0j6
  · exact n4733_0_0j7
  · exact n4733_0_0j8
  · exact n4733_0_0j9
  · exact n4733_0_0j10
private theorem n4734_0_0j0 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t0
private theorem n4734_0_0j1 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t1
private theorem n4734_0_0j2 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t2
private theorem n4734_0_0j3 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t3
private theorem n4734_0_0j5 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t5
private theorem n4734_0_0j6 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4734_0_0v (fun _ => activeSpan127) n4734_0_0t6
private theorem n4734_0_0j7 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t7
private theorem n4734_0_0j8 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t8
private theorem n4734_0_0j9 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4734_0_0v (by simp) n4734_0_0t9
private theorem n4734_0_0j4 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4734_valid endpointValue4735_valid endpointPass4734_4
private theorem n4734_0_0j10 : SpanFeatureComponent (atomOwner ⟨4734,by decide⟩) 127 (⟨16749419,26214400,by decide,by decide⟩ : ℚ) (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4734_valid endpointValue4735_valid endpointPass4734_10
theorem atomReplay4734 : Numerics.SpanFeatureBounds (atomOwner ⟨4734,by decide⟩) (atomSpan ⟨4734,by decide⟩) (atomLeft ⟨4734,by decide⟩) (atomRight ⟨4734,by decide⟩) := by
  have hs : atomSpan ⟨4734,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4734,by decide⟩ = (⟨16749419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4734,by decide⟩ = (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4734_0_0j0
  · exact n4734_0_0j1
  · exact n4734_0_0j2
  · exact n4734_0_0j3
  · exact n4734_0_0j4
  · exact n4734_0_0j5
  · exact n4734_0_0j6
  · exact n4734_0_0j7
  · exact n4734_0_0j8
  · exact n4734_0_0j9
  · exact n4734_0_0j10
private theorem n4735_0_0j0 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t0
private theorem n4735_0_0j1 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t1
private theorem n4735_0_0j2 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t2
private theorem n4735_0_0j3 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t3
private theorem n4735_0_0j5 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t5
private theorem n4735_0_0j6 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4735_0_0v (fun _ => activeSpan127) n4735_0_0t6
private theorem n4735_0_0j7 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t7
private theorem n4735_0_0j8 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t8
private theorem n4735_0_0j9 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4735_0_0v (by simp) n4735_0_0t9
private theorem n4735_0_0j4 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4735_valid endpointValue4736_valid endpointPass4735_4
private theorem n4735_0_0j10 : SpanFeatureComponent (atomOwner ⟨4735,by decide⟩) 127 (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4735_valid endpointValue4736_valid endpointPass4735_10
theorem atomReplay4735 : Numerics.SpanFeatureBounds (atomOwner ⟨4735,by decide⟩) (atomSpan ⟨4735,by decide⟩) (atomLeft ⟨4735,by decide⟩) (atomRight ⟨4735,by decide⟩) := by
  have hs : atomSpan ⟨4735,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4735,by decide⟩ = (⟨28943364923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4735,by decide⟩ = (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4735_0_0j0
  · exact n4735_0_0j1
  · exact n4735_0_0j2
  · exact n4735_0_0j3
  · exact n4735_0_0j4
  · exact n4735_0_0j5
  · exact n4735_0_0j6
  · exact n4735_0_0j7
  · exact n4735_0_0j8
  · exact n4735_0_0j9
  · exact n4735_0_0j10

theorem replayPart147 : CoversIndices AtomReplayed 4704 4736 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4704 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4704
  · intro h
    exact atomReplay4705
  · intro h
    exact atomReplay4706
  · intro h
    exact atomReplay4707
  · intro h
    exact atomReplay4708
  · intro h
    exact atomReplay4709
  · intro h
    exact atomReplay4710
  · intro h
    exact atomReplay4711
  · intro h
    exact atomReplay4712
  · intro h
    exact atomReplay4713
  · intro h
    exact atomReplay4714
  · intro h
    exact atomReplay4715
  · intro h
    exact atomReplay4716
  · intro h
    exact atomReplay4717
  · intro h
    exact atomReplay4718
  · intro h
    exact atomReplay4719
  · intro h
    exact atomReplay4720
  · intro h
    exact atomReplay4721
  · intro h
    exact atomReplay4722
  · intro h
    exact atomReplay4723
  · intro h
    exact atomReplay4724
  · intro h
    exact atomReplay4725
  · intro h
    exact atomReplay4726
  · intro h
    exact atomReplay4727
  · intro h
    exact atomReplay4728
  · intro h
    exact atomReplay4729
  · intro h
    exact atomReplay4730
  · intro h
    exact atomReplay4731
  · intro h
    exact atomReplay4732
  · intro h
    exact atomReplay4733
  · intro h
    exact atomReplay4734
  · intro h
    exact atomReplay4735
end Frankl.CertificateFeature
