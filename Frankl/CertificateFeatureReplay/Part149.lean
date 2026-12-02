import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part149
import Frankl.CertificateFeatureReplay.Part147
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4768_0_0j0 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t0
private theorem n4768_0_0j1 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t1
private theorem n4768_0_0j2 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t2
private theorem n4768_0_0j3 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t3
private theorem n4768_0_0j5 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t5
private theorem n4768_0_0j6 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4768_0_0v (fun _ => activeSpan127) n4768_0_0t6
private theorem n4768_0_0j7 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t7
private theorem n4768_0_0j8 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t8
private theorem n4768_0_0j9 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4768_0_0v (by simp) n4768_0_0t9
private theorem n4768_0_0j4 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4768_valid endpointValue4769_valid endpointPass4768_4
private theorem n4768_0_0j10 : SpanFeatureComponent (atomOwner ⟨4768,by decide⟩) 127 (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4768_valid endpointValue4769_valid endpointPass4768_10
theorem atomReplay4768 : Numerics.SpanFeatureBounds (atomOwner ⟨4768,by decide⟩) (atomSpan ⟨4768,by decide⟩) (atomLeft ⟨4768,by decide⟩) (atomRight ⟨4768,by decide⟩) := by
  have hs : atomSpan ⟨4768,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4768,by decide⟩ = (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4768,by decide⟩ = (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4768_0_0j0
  · exact n4768_0_0j1
  · exact n4768_0_0j2
  · exact n4768_0_0j3
  · exact n4768_0_0j4
  · exact n4768_0_0j5
  · exact n4768_0_0j6
  · exact n4768_0_0j7
  · exact n4768_0_0j8
  · exact n4768_0_0j9
  · exact n4768_0_0j10
private theorem n4769_0_0j0 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t0
private theorem n4769_0_0j1 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t1
private theorem n4769_0_0j2 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t2
private theorem n4769_0_0j3 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t3
private theorem n4769_0_0j5 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t5
private theorem n4769_0_0j6 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4769_0_0v (fun _ => activeSpan127) n4769_0_0t6
private theorem n4769_0_0j7 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t7
private theorem n4769_0_0j8 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t8
private theorem n4769_0_0j9 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4769_0_0v (by simp) n4769_0_0t9
private theorem n4769_0_0j4 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4769_valid endpointValue4770_valid endpointPass4769_4
private theorem n4769_0_0j10 : SpanFeatureComponent (atomOwner ⟨4769,by decide⟩) 127 (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) (⟨4091,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4769_valid endpointValue4770_valid endpointPass4769_10
theorem atomReplay4769 : Numerics.SpanFeatureBounds (atomOwner ⟨4769,by decide⟩) (atomSpan ⟨4769,by decide⟩) (atomLeft ⟨4769,by decide⟩) (atomRight ⟨4769,by decide⟩) := by
  have hs : atomSpan ⟨4769,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4769,by decide⟩ = (⟨28955307457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4769,by decide⟩ = (⟨4091,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4769_0_0j0
  · exact n4769_0_0j1
  · exact n4769_0_0j2
  · exact n4769_0_0j3
  · exact n4769_0_0j4
  · exact n4769_0_0j5
  · exact n4769_0_0j6
  · exact n4769_0_0j7
  · exact n4769_0_0j8
  · exact n4769_0_0j9
  · exact n4769_0_0j10
private theorem n4770_0_0j0 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t0
private theorem n4770_0_0j1 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t1
private theorem n4770_0_0j2 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t2
private theorem n4770_0_0j3 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t3
private theorem n4770_0_0j5 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t5
private theorem n4770_0_0j6 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4770_0_0v (fun _ => activeSpan127) n4770_0_0t6
private theorem n4770_0_0j7 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t7
private theorem n4770_0_0j8 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t8
private theorem n4770_0_0j9 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4770_0_0v (by simp) n4770_0_0t9
private theorem n4770_0_0j4 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4770_valid endpointValue4771_valid endpointPass4770_4
private theorem n4770_0_0j10 : SpanFeatureComponent (atomOwner ⟨4770,by decide⟩) 127 (⟨4091,6400,by decide,by decide⟩ : ℚ) (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4770_valid endpointValue4771_valid endpointPass4770_10
theorem atomReplay4770 : Numerics.SpanFeatureBounds (atomOwner ⟨4770,by decide⟩) (atomSpan ⟨4770,by decide⟩) (atomLeft ⟨4770,by decide⟩) (atomRight ⟨4770,by decide⟩) := by
  have hs : atomSpan ⟨4770,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4770,by decide⟩ = (⟨4091,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4770,by decide⟩ = (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4770_0_0j0
  · exact n4770_0_0j1
  · exact n4770_0_0j2
  · exact n4770_0_0j3
  · exact n4770_0_0j4
  · exact n4770_0_0j5
  · exact n4770_0_0j6
  · exact n4770_0_0j7
  · exact n4770_0_0j8
  · exact n4770_0_0j9
  · exact n4770_0_0j10
private theorem n4771_0_0j0 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t0
private theorem n4771_0_0j1 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t1
private theorem n4771_0_0j2 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t2
private theorem n4771_0_0j3 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t3
private theorem n4771_0_0j5 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t5
private theorem n4771_0_0j6 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4771_0_0v (fun _ => activeSpan127) n4771_0_0t6
private theorem n4771_0_0j7 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t7
private theorem n4771_0_0j8 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t8
private theorem n4771_0_0j9 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4771_0_0v (by simp) n4771_0_0t9
private theorem n4771_0_0j4 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4771_valid endpointValue4772_valid endpointPass4771_4
private theorem n4771_0_0j10 : SpanFeatureComponent (atomOwner ⟨4771,by decide⟩) 127 (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4771_valid endpointValue4772_valid endpointPass4771_10
theorem atomReplay4771 : Numerics.SpanFeatureBounds (atomOwner ⟨4771,by decide⟩) (atomSpan ⟨4771,by decide⟩) (atomLeft ⟨4771,by decide⟩) (atomRight ⟨4771,by decide⟩) := by
  have hs : atomSpan ⟨4771,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4771,by decide⟩ = (⟨28955971007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4771,by decide⟩ = (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4771_0_0j0
  · exact n4771_0_0j1
  · exact n4771_0_0j2
  · exact n4771_0_0j3
  · exact n4771_0_0j4
  · exact n4771_0_0j5
  · exact n4771_0_0j6
  · exact n4771_0_0j7
  · exact n4771_0_0j8
  · exact n4771_0_0j9
  · exact n4771_0_0j10
private theorem n4772_0_0j0 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t0
private theorem n4772_0_0j1 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t1
private theorem n4772_0_0j2 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t2
private theorem n4772_0_0j3 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t3
private theorem n4772_0_0j5 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t5
private theorem n4772_0_0j6 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4772_0_0v (fun _ => activeSpan127) n4772_0_0t6
private theorem n4772_0_0j7 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t7
private theorem n4772_0_0j8 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t8
private theorem n4772_0_0j9 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4772_0_0v (by simp) n4772_0_0t9
private theorem n4772_0_0j4 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4772_valid endpointValue4773_valid endpointPass4772_4
private theorem n4772_0_0j10 : SpanFeatureComponent (atomOwner ⟨4772,by decide⟩) 127 (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) (⟨42898711,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4772_valid endpointValue4773_valid endpointPass4772_10
theorem atomReplay4772 : Numerics.SpanFeatureBounds (atomOwner ⟨4772,by decide⟩) (atomSpan ⟨4772,by decide⟩) (atomLeft ⟨4772,by decide⟩) (atomRight ⟨4772,by decide⟩) := by
  have hs : atomSpan ⟨4772,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4772,by decide⟩ = (⟨3619537631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4772,by decide⟩ = (⟨42898711,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4772_0_0j0
  · exact n4772_0_0j1
  · exact n4772_0_0j2
  · exact n4772_0_0j3
  · exact n4772_0_0j4
  · exact n4772_0_0j5
  · exact n4772_0_0j6
  · exact n4772_0_0j7
  · exact n4772_0_0j8
  · exact n4772_0_0j9
  · exact n4772_0_0j10
private theorem n4773_0_0j0 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t0
private theorem n4773_0_0j1 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t1
private theorem n4773_0_0j2 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t2
private theorem n4773_0_0j3 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t3
private theorem n4773_0_0j5 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t5
private theorem n4773_0_0j6 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4773_0_0v (fun _ => activeSpan127) n4773_0_0t6
private theorem n4773_0_0j7 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t7
private theorem n4773_0_0j8 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t8
private theorem n4773_0_0j9 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4773_0_0v (by simp) n4773_0_0t9
private theorem n4773_0_0j4 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4773_valid endpointValue4774_valid endpointPass4773_4
private theorem n4773_0_0j10 : SpanFeatureComponent (atomOwner ⟨4773,by decide⟩) 127 (⟨42898711,67108864,by decide,by decide⟩ : ℚ) (⟨452452463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4773_valid endpointValue4774_valid endpointPass4773_10
theorem atomReplay4773 : Numerics.SpanFeatureBounds (atomOwner ⟨4773,by decide⟩) (atomSpan ⟨4773,by decide⟩) (atomLeft ⟨4773,by decide⟩) (atomRight ⟨4773,by decide⟩) := by
  have hs : atomSpan ⟨4773,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4773,by decide⟩ = (⟨42898711,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4773,by decide⟩ = (⟨452452463,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4773_0_0j0
  · exact n4773_0_0j1
  · exact n4773_0_0j2
  · exact n4773_0_0j3
  · exact n4773_0_0j4
  · exact n4773_0_0j5
  · exact n4773_0_0j6
  · exact n4773_0_0j7
  · exact n4773_0_0j8
  · exact n4773_0_0j9
  · exact n4773_0_0j10
private theorem n4774_0_0j0 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t0
private theorem n4774_0_0j1 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t1
private theorem n4774_0_0j2 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t2
private theorem n4774_0_0j3 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t3
private theorem n4774_0_0j5 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t5
private theorem n4774_0_0j6 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4774_0_0v (fun _ => activeSpan127) n4774_0_0t6
private theorem n4774_0_0j7 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t7
private theorem n4774_0_0j8 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t8
private theorem n4774_0_0j9 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4774_0_0v (by simp) n4774_0_0t9
private theorem n4774_0_0j4 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4774_valid endpointValue4775_valid endpointPass4774_4
private theorem n4774_0_0j10 : SpanFeatureComponent (atomOwner ⟨4774,by decide⟩) 127 (⟨452452463,707788800,by decide,by decide⟩ : ℚ) (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4774_valid endpointValue4775_valid endpointPass4774_10
theorem atomReplay4774 : Numerics.SpanFeatureBounds (atomOwner ⟨4774,by decide⟩) (atomSpan ⟨4774,by decide⟩) (atomLeft ⟨4774,by decide⟩) (atomRight ⟨4774,by decide⟩) := by
  have hs : atomSpan ⟨4774,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4774,by decide⟩ = (⟨452452463,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4774,by decide⟩ = (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4774_0_0j0
  · exact n4774_0_0j1
  · exact n4774_0_0j2
  · exact n4774_0_0j3
  · exact n4774_0_0j4
  · exact n4774_0_0j5
  · exact n4774_0_0j6
  · exact n4774_0_0j7
  · exact n4774_0_0j8
  · exact n4774_0_0j9
  · exact n4774_0_0j10
private theorem n4775_0_0j0 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t0
private theorem n4775_0_0j1 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t1
private theorem n4775_0_0j2 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t2
private theorem n4775_0_0j3 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t3
private theorem n4775_0_0j5 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t5
private theorem n4775_0_0j6 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4775_0_0v (fun _ => activeSpan127) n4775_0_0t6
private theorem n4775_0_0j7 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t7
private theorem n4775_0_0j8 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t8
private theorem n4775_0_0j9 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4775_0_0v (by simp) n4775_0_0t9
private theorem n4775_0_0j4 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4775_valid endpointValue4776_valid endpointPass4775_4
private theorem n4775_0_0j10 : SpanFeatureComponent (atomOwner ⟨4775,by decide⟩) 127 (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) (⟨134063007,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4775_valid endpointValue4776_valid endpointPass4775_10
theorem atomReplay4775 : Numerics.SpanFeatureBounds (atomOwner ⟨4775,by decide⟩) (atomSpan ⟨4775,by decide⟩) (atomLeft ⟨4775,by decide⟩) (atomRight ⟨4775,by decide⟩) := by
  have hs : atomSpan ⟨4775,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4775,by decide⟩ = (⟨28957284163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4775,by decide⟩ = (⟨134063007,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4775_0_0j0
  · exact n4775_0_0j1
  · exact n4775_0_0j2
  · exact n4775_0_0j3
  · exact n4775_0_0j4
  · exact n4775_0_0j5
  · exact n4775_0_0j6
  · exact n4775_0_0j7
  · exact n4775_0_0j8
  · exact n4775_0_0j9
  · exact n4775_0_0j10
private theorem n4776_0_0j0 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t0
private theorem n4776_0_0j1 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t1
private theorem n4776_0_0j2 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t2
private theorem n4776_0_0j3 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t3
private theorem n4776_0_0j5 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t5
private theorem n4776_0_0j6 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4776_0_0v (fun _ => activeSpan127) n4776_0_0t6
private theorem n4776_0_0j7 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t7
private theorem n4776_0_0j8 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t8
private theorem n4776_0_0j9 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4776_0_0v (by simp) n4776_0_0t9
private theorem n4776_0_0j4 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4776_valid endpointValue4777_valid endpointPass4776_4
private theorem n4776_0_0j10 : SpanFeatureComponent (atomOwner ⟨4776,by decide⟩) 127 (⟨134063007,209715200,by decide,by decide⟩ : ℚ) (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4776_valid endpointValue4777_valid endpointPass4776_10
theorem atomReplay4776 : Numerics.SpanFeatureBounds (atomOwner ⟨4776,by decide⟩) (atomSpan ⟨4776,by decide⟩) (atomLeft ⟨4776,by decide⟩) (atomRight ⟨4776,by decide⟩) := by
  have hs : atomSpan ⟨4776,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4776,by decide⟩ = (⟨134063007,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4776,by decide⟩ = (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4776_0_0j0
  · exact n4776_0_0j1
  · exact n4776_0_0j2
  · exact n4776_0_0j3
  · exact n4776_0_0j4
  · exact n4776_0_0j5
  · exact n4776_0_0j6
  · exact n4776_0_0j7
  · exact n4776_0_0j8
  · exact n4776_0_0j9
  · exact n4776_0_0j10
private theorem n4777_0_0j0 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t0
private theorem n4777_0_0j1 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t1
private theorem n4777_0_0j2 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t2
private theorem n4777_0_0j3 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t3
private theorem n4777_0_0j5 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t5
private theorem n4777_0_0j6 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4777_0_0v (fun _ => activeSpan127) n4777_0_0t6
private theorem n4777_0_0j7 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t7
private theorem n4777_0_0j8 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t8
private theorem n4777_0_0j9 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4777_0_0v (by simp) n4777_0_0t9
private theorem n4777_0_0j4 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4777_valid endpointValue4778_valid endpointPass4777_4
private theorem n4777_0_0j10 : SpanFeatureComponent (atomOwner ⟨4777,by decide⟩) 127 (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) (⟨11311819,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4777_valid endpointValue4778_valid endpointPass4777_10
theorem atomReplay4777 : Numerics.SpanFeatureBounds (atomOwner ⟨4777,by decide⟩) (atomSpan ⟨4777,by decide⟩) (atomLeft ⟨4777,by decide⟩) (atomRight ⟨4777,by decide⟩) := by
  have hs : atomSpan ⟨4777,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4777,by decide⟩ = (⟨28957933673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4777,by decide⟩ = (⟨11311819,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4777_0_0j0
  · exact n4777_0_0j1
  · exact n4777_0_0j2
  · exact n4777_0_0j3
  · exact n4777_0_0j4
  · exact n4777_0_0j5
  · exact n4777_0_0j6
  · exact n4777_0_0j7
  · exact n4777_0_0j8
  · exact n4777_0_0j9
  · exact n4777_0_0j10
private theorem n4778_0_0j0 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t0
private theorem n4778_0_0j1 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t1
private theorem n4778_0_0j2 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t2
private theorem n4778_0_0j3 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t3
private theorem n4778_0_0j5 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t5
private theorem n4778_0_0j6 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4778_0_0v (fun _ => activeSpan127) n4778_0_0t6
private theorem n4778_0_0j7 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t7
private theorem n4778_0_0j8 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t8
private theorem n4778_0_0j9 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4778_0_0v (by simp) n4778_0_0t9
private theorem n4778_0_0j4 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4778_valid endpointValue4779_valid endpointPass4778_4
private theorem n4778_0_0j10 : SpanFeatureComponent (atomOwner ⟨4778,by decide⟩) 127 (⟨11311819,17694720,by decide,by decide⟩ : ℚ) (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4778_valid endpointValue4779_valid endpointPass4778_10
theorem atomReplay4778 : Numerics.SpanFeatureBounds (atomOwner ⟨4778,by decide⟩) (atomSpan ⟨4778,by decide⟩) (atomLeft ⟨4778,by decide⟩) (atomRight ⟨4778,by decide⟩) := by
  have hs : atomSpan ⟨4778,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4778,by decide⟩ = (⟨11311819,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4778,by decide⟩ = (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4778_0_0j0
  · exact n4778_0_0j1
  · exact n4778_0_0j2
  · exact n4778_0_0j3
  · exact n4778_0_0j4
  · exact n4778_0_0j5
  · exact n4778_0_0j6
  · exact n4778_0_0j7
  · exact n4778_0_0j8
  · exact n4778_0_0j9
  · exact n4778_0_0j10
private theorem n4779_0_0j0 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t0
private theorem n4779_0_0j1 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t1
private theorem n4779_0_0j2 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t2
private theorem n4779_0_0j3 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t3
private theorem n4779_0_0j5 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t5
private theorem n4779_0_0j6 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4779_0_0v (fun _ => activeSpan127) n4779_0_0t6
private theorem n4779_0_0j7 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t7
private theorem n4779_0_0j8 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t8
private theorem n4779_0_0j9 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4779_0_0v (by simp) n4779_0_0t9
private theorem n4779_0_0j4 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4779_valid endpointValue4780_valid endpointPass4779_4
private theorem n4779_0_0j10 : SpanFeatureComponent (atomOwner ⟨4779,by decide⟩) 127 (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4779_valid endpointValue4780_valid endpointPass4779_10
theorem atomReplay4779 : Numerics.SpanFeatureBounds (atomOwner ⟨4779,by decide⟩) (atomSpan ⟨4779,by decide⟩) (atomLeft ⟨4779,by decide⟩) (atomRight ⟨4779,by decide⟩) := by
  have hs : atomSpan ⟨4779,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4779,by decide⟩ = (⟨1072539941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4779,by decide⟩ = (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4779_0_0j0
  · exact n4779_0_0j1
  · exact n4779_0_0j2
  · exact n4779_0_0j3
  · exact n4779_0_0j4
  · exact n4779_0_0j5
  · exact n4779_0_0j6
  · exact n4779_0_0j7
  · exact n4779_0_0j8
  · exact n4779_0_0j9
  · exact n4779_0_0j10
private theorem n4780_0_0j0 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t0
private theorem n4780_0_0j1 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t1
private theorem n4780_0_0j2 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t2
private theorem n4780_0_0j3 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t3
private theorem n4780_0_0j5 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t5
private theorem n4780_0_0j6 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4780_0_0v (fun _ => activeSpan127) n4780_0_0t6
private theorem n4780_0_0j7 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t7
private theorem n4780_0_0j8 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t8
private theorem n4780_0_0j9 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4780_0_0v (by simp) n4780_0_0t9
private theorem n4780_0_0j4 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4780_valid endpointValue4781_valid endpointPass4780_4
private theorem n4780_0_0j10 : SpanFeatureComponent (atomOwner ⟨4780,by decide⟩) 127 (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4780_valid endpointValue4781_valid endpointPass4780_10
theorem atomReplay4780 : Numerics.SpanFeatureBounds (atomOwner ⟨4780,by decide⟩) (atomSpan ⟨4780,by decide⟩) (atomLeft ⟨4780,by decide⟩) (atomRight ⟨4780,by decide⟩) := by
  have hs : atomSpan ⟨4780,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4780,by decide⟩ = (⟨3619862371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4780,by decide⟩ = (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4780_0_0j0
  · exact n4780_0_0j1
  · exact n4780_0_0j2
  · exact n4780_0_0j3
  · exact n4780_0_0j4
  · exact n4780_0_0j5
  · exact n4780_0_0j6
  · exact n4780_0_0j7
  · exact n4780_0_0j8
  · exact n4780_0_0j9
  · exact n4780_0_0j10
private theorem n4781_0_0j0 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t0
private theorem n4781_0_0j1 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t1
private theorem n4781_0_0j2 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t2
private theorem n4781_0_0j3 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t3
private theorem n4781_0_0j5 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t5
private theorem n4781_0_0j6 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4781_0_0v (fun _ => activeSpan127) n4781_0_0t6
private theorem n4781_0_0j7 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t7
private theorem n4781_0_0j8 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t8
private theorem n4781_0_0j9 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4781_0_0v (by simp) n4781_0_0t9
private theorem n4781_0_0j4 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4781_valid endpointValue4782_valid endpointPass4781_4
private theorem n4781_0_0j10 : SpanFeatureComponent (atomOwner ⟨4781,by decide⟩) 127 (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) (⟨16758991,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4781_valid endpointValue4782_valid endpointPass4781_10
theorem atomReplay4781 : Numerics.SpanFeatureBounds (atomOwner ⟨4781,by decide⟩) (atomSpan ⟨4781,by decide⟩) (atomLeft ⟨4781,by decide⟩) (atomRight ⟨4781,by decide⟩) := by
  have hs : atomSpan ⟨4781,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4781,by decide⟩ = (⟨28959218317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4781,by decide⟩ = (⟨16758991,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4781_0_0j0
  · exact n4781_0_0j1
  · exact n4781_0_0j2
  · exact n4781_0_0j3
  · exact n4781_0_0j4
  · exact n4781_0_0j5
  · exact n4781_0_0j6
  · exact n4781_0_0j7
  · exact n4781_0_0j8
  · exact n4781_0_0j9
  · exact n4781_0_0j10
private theorem n4782_0_0j0 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t0
private theorem n4782_0_0j1 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t1
private theorem n4782_0_0j2 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t2
private theorem n4782_0_0j3 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t3
private theorem n4782_0_0j5 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t5
private theorem n4782_0_0j6 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4782_0_0v (fun _ => activeSpan127) n4782_0_0t6
private theorem n4782_0_0j7 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t7
private theorem n4782_0_0j8 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t8
private theorem n4782_0_0j9 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4782_0_0v (by simp) n4782_0_0t9
private theorem n4782_0_0j4 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4782_valid endpointValue4783_valid endpointPass4782_4
private theorem n4782_0_0j10 : SpanFeatureComponent (atomOwner ⟨4782,by decide⟩) 127 (⟨16758991,26214400,by decide,by decide⟩ : ℚ) (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4782_valid endpointValue4783_valid endpointPass4782_10
theorem atomReplay4782 : Numerics.SpanFeatureBounds (atomOwner ⟨4782,by decide⟩) (atomSpan ⟨4782,by decide⟩) (atomLeft ⟨4782,by decide⟩) (atomRight ⟨4782,by decide⟩) := by
  have hs : atomSpan ⟨4782,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4782,by decide⟩ = (⟨16758991,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4782,by decide⟩ = (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4782_0_0j0
  · exact n4782_0_0j1
  · exact n4782_0_0j2
  · exact n4782_0_0j3
  · exact n4782_0_0j4
  · exact n4782_0_0j5
  · exact n4782_0_0j6
  · exact n4782_0_0j7
  · exact n4782_0_0j8
  · exact n4782_0_0j9
  · exact n4782_0_0j10
private theorem n4783_0_0j0 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t0
private theorem n4783_0_0j1 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t1
private theorem n4783_0_0j2 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t2
private theorem n4783_0_0j3 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t3
private theorem n4783_0_0j5 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t5
private theorem n4783_0_0j6 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4783_0_0v (fun _ => activeSpan127) n4783_0_0t6
private theorem n4783_0_0j7 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t7
private theorem n4783_0_0j8 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t8
private theorem n4783_0_0j9 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4783_0_0v (by simp) n4783_0_0t9
private theorem n4783_0_0j4 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4783_valid endpointValue4784_valid endpointPass4783_4
private theorem n4783_0_0j10 : SpanFeatureComponent (atomOwner ⟨4783,by decide⟩) 127 (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4783_valid endpointValue4784_valid endpointPass4783_10
theorem atomReplay4783 : Numerics.SpanFeatureBounds (atomOwner ⟨4783,by decide⟩) (atomSpan ⟨4783,by decide⟩) (atomLeft ⟨4783,by decide⟩) (atomRight ⟨4783,by decide⟩) := by
  have hs : atomSpan ⟨4783,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4783,by decide⟩ = (⟨5791970671,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4783,by decide⟩ = (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4783_0_0j0
  · exact n4783_0_0j1
  · exact n4783_0_0j2
  · exact n4783_0_0j3
  · exact n4783_0_0j4
  · exact n4783_0_0j5
  · exact n4783_0_0j6
  · exact n4783_0_0j7
  · exact n4783_0_0j8
  · exact n4783_0_0j9
  · exact n4783_0_0j10
private theorem n4784_0_0j0 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t0
private theorem n4784_0_0j1 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t1
private theorem n4784_0_0j2 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t2
private theorem n4784_0_0j3 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t3
private theorem n4784_0_0j5 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t5
private theorem n4784_0_0j6 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4784_0_0v (fun _ => activeSpan127) n4784_0_0t6
private theorem n4784_0_0j7 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t7
private theorem n4784_0_0j8 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t8
private theorem n4784_0_0j9 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4784_0_0v (by simp) n4784_0_0t9
private theorem n4784_0_0j4 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4784_valid endpointValue4785_valid endpointPass4784_4
private theorem n4784_0_0j10 : SpanFeatureComponent (atomOwner ⟨4784,by decide⟩) 127 (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4784_valid endpointValue4785_valid endpointPass4784_10
theorem atomReplay4784 : Numerics.SpanFeatureBounds (atomOwner ⟨4784,by decide⟩) (atomSpan ⟨4784,by decide⟩) (atomLeft ⟨4784,by decide⟩) (atomRight ⟨4784,by decide⟩) := by
  have hs : atomSpan ⟨4784,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4784,by decide⟩ = (⟨3620021129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4784,by decide⟩ = (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4784_0_0j0
  · exact n4784_0_0j1
  · exact n4784_0_0j2
  · exact n4784_0_0j3
  · exact n4784_0_0j4
  · exact n4784_0_0j5
  · exact n4784_0_0j6
  · exact n4784_0_0j7
  · exact n4784_0_0j8
  · exact n4784_0_0j9
  · exact n4784_0_0j10
private theorem n4785_0_0j0 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t0
private theorem n4785_0_0j1 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t1
private theorem n4785_0_0j2 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t2
private theorem n4785_0_0j3 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t3
private theorem n4785_0_0j5 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t5
private theorem n4785_0_0j6 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4785_0_0v (fun _ => activeSpan127) n4785_0_0t6
private theorem n4785_0_0j7 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t7
private theorem n4785_0_0j8 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t8
private theorem n4785_0_0j9 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4785_0_0v (by simp) n4785_0_0t9
private theorem n4785_0_0j4 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4785_valid endpointValue4786_valid endpointPass4785_4
private theorem n4785_0_0j10 : SpanFeatureComponent (atomOwner ⟨4785,by decide⟩) 127 (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) (⟨7070507,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4785_valid endpointValue4786_valid endpointPass4785_10
theorem atomReplay4785 : Numerics.SpanFeatureBounds (atomOwner ⟨4785,by decide⟩) (atomSpan ⟨4785,by decide⟩) (atomLeft ⟨4785,by decide⟩) (atomRight ⟨4785,by decide⟩) := by
  have hs : atomSpan ⟨4785,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4785,by decide⟩ = (⟨1072610499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4785,by decide⟩ = (⟨7070507,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4785_0_0j0
  · exact n4785_0_0j1
  · exact n4785_0_0j2
  · exact n4785_0_0j3
  · exact n4785_0_0j4
  · exact n4785_0_0j5
  · exact n4785_0_0j6
  · exact n4785_0_0j7
  · exact n4785_0_0j8
  · exact n4785_0_0j9
  · exact n4785_0_0j10
private theorem n4786_0_0j0 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t0
private theorem n4786_0_0j1 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t1
private theorem n4786_0_0j2 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t2
private theorem n4786_0_0j3 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t3
private theorem n4786_0_0j5 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t5
private theorem n4786_0_0j6 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4786_0_0v (fun _ => activeSpan127) n4786_0_0t6
private theorem n4786_0_0j7 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t7
private theorem n4786_0_0j8 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t8
private theorem n4786_0_0j9 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4786_0_0v (by simp) n4786_0_0t9
private theorem n4786_0_0j4 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4786_valid endpointValue4787_valid endpointPass4786_4
private theorem n4786_0_0j10 : SpanFeatureComponent (atomOwner ⟨4786,by decide⟩) 127 (⟨7070507,11059200,by decide,by decide⟩ : ℚ) (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4786_valid endpointValue4787_valid endpointPass4786_10
theorem atomReplay4786 : Numerics.SpanFeatureBounds (atomOwner ⟨4786,by decide⟩) (atomSpan ⟨4786,by decide⟩) (atomLeft ⟨4786,by decide⟩) (atomRight ⟨4786,by decide⟩) := by
  have hs : atomSpan ⟨4786,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4786,by decide⟩ = (⟨7070507,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4786,by decide⟩ = (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4786_0_0j0
  · exact n4786_0_0j1
  · exact n4786_0_0j2
  · exact n4786_0_0j3
  · exact n4786_0_0j4
  · exact n4786_0_0j5
  · exact n4786_0_0j6
  · exact n4786_0_0j7
  · exact n4786_0_0j8
  · exact n4786_0_0j9
  · exact n4786_0_0j10
private theorem n4787_0_0j0 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t0
private theorem n4787_0_0j1 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t1
private theorem n4787_0_0j2 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t2
private theorem n4787_0_0j3 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t3
private theorem n4787_0_0j5 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t5
private theorem n4787_0_0j6 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4787_0_0v (fun _ => activeSpan127) n4787_0_0t6
private theorem n4787_0_0j7 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t7
private theorem n4787_0_0j8 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t8
private theorem n4787_0_0j9 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4787_0_0v (by simp) n4787_0_0t9
private theorem n4787_0_0j4 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4787_valid endpointValue4788_valid endpointPass4787_4
private theorem n4787_0_0j10 : SpanFeatureComponent (atomOwner ⟨4787,by decide⟩) 127 (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) (⟨26816129,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4787_valid endpointValue4788_valid endpointPass4787_10
theorem atomReplay4787 : Numerics.SpanFeatureBounds (atomOwner ⟨4787,by decide⟩) (atomSpan ⟨4787,by decide⟩) (atomLeft ⟨4787,by decide⟩) (atomRight ⟨4787,by decide⟩) := by
  have hs : atomSpan ⟨4787,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4787,by decide⟩ = (⟨28961108623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4787,by decide⟩ = (⟨26816129,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4787_0_0j0
  · exact n4787_0_0j1
  · exact n4787_0_0j2
  · exact n4787_0_0j3
  · exact n4787_0_0j4
  · exact n4787_0_0j5
  · exact n4787_0_0j6
  · exact n4787_0_0j7
  · exact n4787_0_0j8
  · exact n4787_0_0j9
  · exact n4787_0_0j10
private theorem n4788_0_0j0 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t0
private theorem n4788_0_0j1 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t1
private theorem n4788_0_0j2 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t2
private theorem n4788_0_0j3 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t3
private theorem n4788_0_0j5 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t5
private theorem n4788_0_0j6 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4788_0_0v (fun _ => activeSpan127) n4788_0_0t6
private theorem n4788_0_0j7 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t7
private theorem n4788_0_0j8 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t8
private theorem n4788_0_0j9 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4788_0_0v (by simp) n4788_0_0t9
private theorem n4788_0_0j4 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4788_valid endpointValue4789_valid endpointPass4788_4
private theorem n4788_0_0j10 : SpanFeatureComponent (atomOwner ⟨4788,by decide⟩) 127 (⟨26816129,41943040,by decide,by decide⟩ : ℚ) (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4788_valid endpointValue4789_valid endpointPass4788_10
theorem atomReplay4788 : Numerics.SpanFeatureBounds (atomOwner ⟨4788,by decide⟩) (atomSpan ⟨4788,by decide⟩) (atomLeft ⟨4788,by decide⟩) (atomRight ⟨4788,by decide⟩) := by
  have hs : atomSpan ⟨4788,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4788,by decide⟩ = (⟨26816129,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4788,by decide⟩ = (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4788_0_0j0
  · exact n4788_0_0j1
  · exact n4788_0_0j2
  · exact n4788_0_0j3
  · exact n4788_0_0j4
  · exact n4788_0_0j5
  · exact n4788_0_0j6
  · exact n4788_0_0j7
  · exact n4788_0_0j8
  · exact n4788_0_0j9
  · exact n4788_0_0j10
private theorem n4789_0_0j0 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t0
private theorem n4789_0_0j1 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t1
private theorem n4789_0_0j2 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t2
private theorem n4789_0_0j3 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t3
private theorem n4789_0_0j5 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t5
private theorem n4789_0_0j6 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4789_0_0v (fun _ => activeSpan127) n4789_0_0t6
private theorem n4789_0_0j7 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t7
private theorem n4789_0_0j8 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t8
private theorem n4789_0_0j9 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4789_0_0v (by simp) n4789_0_0t9
private theorem n4789_0_0j4 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4789_valid endpointValue4790_valid endpointPass4789_4
private theorem n4789_0_0j10 : SpanFeatureComponent (atomOwner ⟨4789,by decide⟩) 127 (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) (⟨452531827,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4789_valid endpointValue4790_valid endpointPass4789_10
theorem atomReplay4789 : Numerics.SpanFeatureBounds (atomOwner ⟨4789,by decide⟩) (atomSpan ⟨4789,by decide⟩) (atomLeft ⟨4789,by decide⟩) (atomRight ⟨4789,by decide⟩) := by
  have hs : atomSpan ⟨4789,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4789,by decide⟩ = (⟨28961728757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4789,by decide⟩ = (⟨452531827,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4789_0_0j0
  · exact n4789_0_0j1
  · exact n4789_0_0j2
  · exact n4789_0_0j3
  · exact n4789_0_0j4
  · exact n4789_0_0j5
  · exact n4789_0_0j6
  · exact n4789_0_0j7
  · exact n4789_0_0j8
  · exact n4789_0_0j9
  · exact n4789_0_0j10
private theorem n4790_0_0j0 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t0
private theorem n4790_0_0j1 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t1
private theorem n4790_0_0j2 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t2
private theorem n4790_0_0j3 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t3
private theorem n4790_0_0j5 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t5
private theorem n4790_0_0j6 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4790_0_0v (fun _ => activeSpan127) n4790_0_0t6
private theorem n4790_0_0j7 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t7
private theorem n4790_0_0j8 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t8
private theorem n4790_0_0j9 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4790_0_0v (by simp) n4790_0_0t9
private theorem n4790_0_0j4 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4790_valid endpointValue4791_valid endpointPass4790_4
private theorem n4790_0_0j10 : SpanFeatureComponent (atomOwner ⟨4790,by decide⟩) 127 (⟨452531827,707788800,by decide,by decide⟩ : ℚ) (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4790_valid endpointValue4791_valid endpointPass4790_10
theorem atomReplay4790 : Numerics.SpanFeatureBounds (atomOwner ⟨4790,by decide⟩) (atomSpan ⟨4790,by decide⟩) (atomLeft ⟨4790,by decide⟩) (atomRight ⟨4790,by decide⟩) := by
  have hs : atomSpan ⟨4790,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4790,by decide⟩ = (⟨452531827,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4790,by decide⟩ = (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4790_0_0j0
  · exact n4790_0_0j1
  · exact n4790_0_0j2
  · exact n4790_0_0j3
  · exact n4790_0_0j4
  · exact n4790_0_0j5
  · exact n4790_0_0j6
  · exact n4790_0_0j7
  · exact n4790_0_0j8
  · exact n4790_0_0j9
  · exact n4790_0_0j10
private theorem n4791_0_0j0 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t0
private theorem n4791_0_0j1 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t1
private theorem n4791_0_0j2 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t2
private theorem n4791_0_0j3 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t3
private theorem n4791_0_0j5 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t5
private theorem n4791_0_0j6 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4791_0_0v (fun _ => activeSpan127) n4791_0_0t6
private theorem n4791_0_0j7 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t7
private theorem n4791_0_0j8 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t8
private theorem n4791_0_0j9 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4791_0_0v (by simp) n4791_0_0t9
private theorem n4791_0_0j4 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4791_valid endpointValue4792_valid endpointPass4791_4
private theorem n4791_0_0j10 : SpanFeatureComponent (atomOwner ⟨4791,by decide⟩) 127 (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4791_valid endpointValue4792_valid endpointPass4791_10
theorem atomReplay4791 : Numerics.SpanFeatureBounds (atomOwner ⟨4791,by decide⟩) (atomSpan ⟨4791,by decide⟩) (atomLeft ⟨4791,by decide⟩) (atomRight ⟨4791,by decide⟩) := by
  have hs : atomSpan ⟨4791,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4791,by decide⟩ = (⟨1072679401,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4791,by decide⟩ = (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4791_0_0j0
  · exact n4791_0_0j1
  · exact n4791_0_0j2
  · exact n4791_0_0j3
  · exact n4791_0_0j4
  · exact n4791_0_0j5
  · exact n4791_0_0j6
  · exact n4791_0_0j7
  · exact n4791_0_0j8
  · exact n4791_0_0j9
  · exact n4791_0_0j10
private theorem n4792_0_0j0 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t0
private theorem n4792_0_0j1 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t1
private theorem n4792_0_0j2 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t2
private theorem n4792_0_0j3 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t3
private theorem n4792_0_0j5 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t5
private theorem n4792_0_0j6 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4792_0_0v (fun _ => activeSpan127) n4792_0_0t6
private theorem n4792_0_0j7 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t7
private theorem n4792_0_0j8 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t8
private theorem n4792_0_0j9 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4792_0_0v (by simp) n4792_0_0t9
private theorem n4792_0_0j4 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4792_valid endpointValue4793_valid endpointPass4792_4
private theorem n4792_0_0j10 : SpanFeatureComponent (atomOwner ⟨4792,by decide⟩) 127 (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4792_valid endpointValue4793_valid endpointPass4792_10
theorem atomReplay4792 : Numerics.SpanFeatureBounds (atomOwner ⟨4792,by decide⟩) (atomSpan ⟨4792,by decide⟩) (atomLeft ⟨4792,by decide⟩) (atomRight ⟨4792,by decide⟩) := by
  have hs : atomSpan ⟨4792,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4792,by decide⟩ = (⟨3620331181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4792,by decide⟩ = (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4792_0_0j0
  · exact n4792_0_0j1
  · exact n4792_0_0j2
  · exact n4792_0_0j3
  · exact n4792_0_0j4
  · exact n4792_0_0j5
  · exact n4792_0_0j6
  · exact n4792_0_0j7
  · exact n4792_0_0j8
  · exact n4792_0_0j9
  · exact n4792_0_0j10
private theorem n4793_0_0j0 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t0
private theorem n4793_0_0j1 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t1
private theorem n4793_0_0j2 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t2
private theorem n4793_0_0j3 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t3
private theorem n4793_0_0j5 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t5
private theorem n4793_0_0j6 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4793_0_0v (fun _ => activeSpan127) n4793_0_0t6
private theorem n4793_0_0j7 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t7
private theorem n4793_0_0j8 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t8
private theorem n4793_0_0j9 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4793_0_0v (by simp) n4793_0_0t9
private theorem n4793_0_0j4 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4793_valid endpointValue4794_valid endpointPass4793_4
private theorem n4793_0_0j10 : SpanFeatureComponent (atomOwner ⟨4793,by decide⟩) 127 (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) (⟨2095143,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4793_valid endpointValue4794_valid endpointPass4793_10
theorem atomReplay4793 : Numerics.SpanFeatureBounds (atomOwner ⟨4793,by decide⟩) (atomSpan ⟨4793,by decide⟩) (atomLeft ⟨4793,by decide⟩) (atomRight ⟨4793,by decide⟩) := by
  have hs : atomSpan ⟨4793,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4793,by decide⟩ = (⟨5792590757,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4793,by decide⟩ = (⟨2095143,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4793_0_0j0
  · exact n4793_0_0j1
  · exact n4793_0_0j2
  · exact n4793_0_0j3
  · exact n4793_0_0j4
  · exact n4793_0_0j5
  · exact n4793_0_0j6
  · exact n4793_0_0j7
  · exact n4793_0_0j8
  · exact n4793_0_0j9
  · exact n4793_0_0j10
private theorem n4794_0_0j0 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t0
private theorem n4794_0_0j1 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t1
private theorem n4794_0_0j2 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t2
private theorem n4794_0_0j3 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t3
private theorem n4794_0_0j5 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t5
private theorem n4794_0_0j6 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4794_0_0v (fun _ => activeSpan127) n4794_0_0t6
private theorem n4794_0_0j7 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t7
private theorem n4794_0_0j8 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t8
private theorem n4794_0_0j9 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4794_0_0v (by simp) n4794_0_0t9
private theorem n4794_0_0j4 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4794_valid endpointValue4795_valid endpointPass4794_4
private theorem n4794_0_0j10 : SpanFeatureComponent (atomOwner ⟨4794,by decide⟩) 127 (⟨2095143,3276800,by decide,by decide⟩ : ℚ) (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4794_valid endpointValue4795_valid endpointPass4794_10
theorem atomReplay4794 : Numerics.SpanFeatureBounds (atomOwner ⟨4794,by decide⟩) (atomSpan ⟨4794,by decide⟩) (atomLeft ⟨4794,by decide⟩) (atomRight ⟨4794,by decide⟩) := by
  have hs : atomSpan ⟨4794,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4794,by decide⟩ = (⟨2095143,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4794,by decide⟩ = (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4794_0_0j0
  · exact n4794_0_0j1
  · exact n4794_0_0j2
  · exact n4794_0_0j3
  · exact n4794_0_0j4
  · exact n4794_0_0j5
  · exact n4794_0_0j6
  · exact n4794_0_0j7
  · exact n4794_0_0j8
  · exact n4794_0_0j9
  · exact n4794_0_0j10
private theorem n4795_0_0j0 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t0
private theorem n4795_0_0j1 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t1
private theorem n4795_0_0j2 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t2
private theorem n4795_0_0j3 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t3
private theorem n4795_0_0j5 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t5
private theorem n4795_0_0j6 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4795_0_0v (fun _ => activeSpan127) n4795_0_0t6
private theorem n4795_0_0j7 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t7
private theorem n4795_0_0j8 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t8
private theorem n4795_0_0j9 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4795_0_0v (by simp) n4795_0_0t9
private theorem n4795_0_0j4 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4795_valid endpointValue4796_valid endpointPass4795_4
private theorem n4795_0_0j10 : SpanFeatureComponent (atomOwner ⟨4795,by decide⟩) 127 (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4795_valid endpointValue4796_valid endpointPass4795_10
theorem atomReplay4795 : Numerics.SpanFeatureBounds (atomOwner ⟨4795,by decide⟩) (atomSpan ⟨4795,by decide⟩) (atomLeft ⟨4795,by decide⟩) (atomRight ⟨4795,by decide⟩) := by
  have hs : atomSpan ⟨4795,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4795,by decide⟩ = (⟨28963558583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4795,by decide⟩ = (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4795_0_0j0
  · exact n4795_0_0j1
  · exact n4795_0_0j2
  · exact n4795_0_0j3
  · exact n4795_0_0j4
  · exact n4795_0_0j5
  · exact n4795_0_0j6
  · exact n4795_0_0j7
  · exact n4795_0_0j8
  · exact n4795_0_0j9
  · exact n4795_0_0j10
private theorem n4796_0_0j0 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t0
private theorem n4796_0_0j1 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t1
private theorem n4796_0_0j2 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t2
private theorem n4796_0_0j3 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t3
private theorem n4796_0_0j5 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t5
private theorem n4796_0_0j6 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4796_0_0v (fun _ => activeSpan127) n4796_0_0t6
private theorem n4796_0_0j7 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t7
private theorem n4796_0_0j8 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t8
private theorem n4796_0_0j9 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4796_0_0v (by simp) n4796_0_0t9
private theorem n4796_0_0j4 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4796_valid endpointValue4797_valid endpointPass4796_4
private theorem n4796_0_0j10 : SpanFeatureComponent (atomOwner ⟨4796,by decide⟩) 127 (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4796_valid endpointValue4797_valid endpointPass4796_10
theorem atomReplay4796 : Numerics.SpanFeatureBounds (atomOwner ⟨4796,by decide⟩) (atomSpan ⟨4796,by decide⟩) (atomLeft ⟨4796,by decide⟩) (atomRight ⟨4796,by decide⟩) := by
  have hs : atomSpan ⟨4796,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4796,by decide⟩ = (⟨3620482379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4796,by decide⟩ = (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4796_0_0j0
  · exact n4796_0_0j1
  · exact n4796_0_0j2
  · exact n4796_0_0j3
  · exact n4796_0_0j4
  · exact n4796_0_0j5
  · exact n4796_0_0j6
  · exact n4796_0_0j7
  · exact n4796_0_0j8
  · exact n4796_0_0j9
  · exact n4796_0_0j10
private theorem n4797_0_0j0 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t0
private theorem n4797_0_0j1 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t1
private theorem n4797_0_0j2 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t2
private theorem n4797_0_0j3 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t3
private theorem n4797_0_0j5 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t5
private theorem n4797_0_0j6 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4797_0_0v (fun _ => activeSpan127) n4797_0_0t6
private theorem n4797_0_0j7 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t7
private theorem n4797_0_0j8 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t8
private theorem n4797_0_0j9 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4797_0_0v (by simp) n4797_0_0t9
private theorem n4797_0_0j4 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4797_valid endpointValue4798_valid endpointPass4797_4
private theorem n4797_0_0j10 : SpanFeatureComponent (atomOwner ⟨4797,by decide⟩) 127 (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) (⟨18102785,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4797_valid endpointValue4798_valid endpointPass4797_10
theorem atomReplay4797 : Numerics.SpanFeatureBounds (atomOwner ⟨4797,by decide⟩) (atomSpan ⟨4797,by decide⟩) (atomLeft ⟨4797,by decide⟩) (atomRight ⟨4797,by decide⟩) := by
  have hs : atomSpan ⟨4797,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4797,by decide⟩ = (⟨1072746599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4797,by decide⟩ = (⟨18102785,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4797_0_0j0
  · exact n4797_0_0j1
  · exact n4797_0_0j2
  · exact n4797_0_0j3
  · exact n4797_0_0j4
  · exact n4797_0_0j5
  · exact n4797_0_0j6
  · exact n4797_0_0j7
  · exact n4797_0_0j8
  · exact n4797_0_0j9
  · exact n4797_0_0j10
private theorem n4798_0_0j0 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t0
private theorem n4798_0_0j1 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t1
private theorem n4798_0_0j2 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t2
private theorem n4798_0_0j3 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t3
private theorem n4798_0_0j5 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t5
private theorem n4798_0_0j6 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4798_0_0v (fun _ => activeSpan127) n4798_0_0t6
private theorem n4798_0_0j7 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t7
private theorem n4798_0_0j8 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t8
private theorem n4798_0_0j9 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4798_0_0v (by simp) n4798_0_0t9
private theorem n4798_0_0j4 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4798_valid endpointValue4799_valid endpointPass4798_4
private theorem n4798_0_0j10 : SpanFeatureComponent (atomOwner ⟨4798,by decide⟩) 127 (⟨18102785,28311552,by decide,by decide⟩ : ℚ) (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4798_valid endpointValue4799_valid endpointPass4798_10
theorem atomReplay4798 : Numerics.SpanFeatureBounds (atomOwner ⟨4798,by decide⟩) (atomSpan ⟨4798,by decide⟩) (atomLeft ⟨4798,by decide⟩) (atomRight ⟨4798,by decide⟩) := by
  have hs : atomSpan ⟨4798,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4798,by decide⟩ = (⟨18102785,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4798,by decide⟩ = (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4798_0_0j0
  · exact n4798_0_0j1
  · exact n4798_0_0j2
  · exact n4798_0_0j3
  · exact n4798_0_0j4
  · exact n4798_0_0j5
  · exact n4798_0_0j6
  · exact n4798_0_0j7
  · exact n4798_0_0j8
  · exact n4798_0_0j9
  · exact n4798_0_0j10
private theorem n4799_0_0j0 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t0
private theorem n4799_0_0j1 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t1
private theorem n4799_0_0j2 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t2
private theorem n4799_0_0j3 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t3
private theorem n4799_0_0j5 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t5
private theorem n4799_0_0j6 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4799_0_0v (fun _ => activeSpan127) n4799_0_0t6
private theorem n4799_0_0j7 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t7
private theorem n4799_0_0j8 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t8
private theorem n4799_0_0j9 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4799_0_0v (by simp) n4799_0_0t9
private theorem n4799_0_0j4 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4799_valid endpointValue4800_valid endpointPass4799_4
private theorem n4799_0_0j10 : SpanFeatureComponent (atomOwner ⟨4799,by decide⟩) 127 (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) (⟨134097443,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4799_valid endpointValue4800_valid endpointPass4799_10
theorem atomReplay4799 : Numerics.SpanFeatureBounds (atomOwner ⟨4799,by decide⟩) (atomSpan ⟨4799,by decide⟩) (atomLeft ⟨4799,by decide⟩) (atomRight ⟨4799,by decide⟩) := by
  have hs : atomSpan ⟨4799,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4799,by decide⟩ = (⟨28964752507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4799,by decide⟩ = (⟨134097443,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4799_0_0j0
  · exact n4799_0_0j1
  · exact n4799_0_0j2
  · exact n4799_0_0j3
  · exact n4799_0_0j4
  · exact n4799_0_0j5
  · exact n4799_0_0j6
  · exact n4799_0_0j7
  · exact n4799_0_0j8
  · exact n4799_0_0j9
  · exact n4799_0_0j10

theorem replayPart149 : CoversIndices AtomReplayed 4768 4800 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4768 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4768
  · intro h
    exact atomReplay4769
  · intro h
    exact atomReplay4770
  · intro h
    exact atomReplay4771
  · intro h
    exact atomReplay4772
  · intro h
    exact atomReplay4773
  · intro h
    exact atomReplay4774
  · intro h
    exact atomReplay4775
  · intro h
    exact atomReplay4776
  · intro h
    exact atomReplay4777
  · intro h
    exact atomReplay4778
  · intro h
    exact atomReplay4779
  · intro h
    exact atomReplay4780
  · intro h
    exact atomReplay4781
  · intro h
    exact atomReplay4782
  · intro h
    exact atomReplay4783
  · intro h
    exact atomReplay4784
  · intro h
    exact atomReplay4785
  · intro h
    exact atomReplay4786
  · intro h
    exact atomReplay4787
  · intro h
    exact atomReplay4788
  · intro h
    exact atomReplay4789
  · intro h
    exact atomReplay4790
  · intro h
    exact atomReplay4791
  · intro h
    exact atomReplay4792
  · intro h
    exact atomReplay4793
  · intro h
    exact atomReplay4794
  · intro h
    exact atomReplay4795
  · intro h
    exact atomReplay4796
  · intro h
    exact atomReplay4797
  · intro h
    exact atomReplay4798
  · intro h
    exact atomReplay4799
end Frankl.CertificateFeature
