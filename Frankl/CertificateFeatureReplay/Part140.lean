import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part140
import Frankl.CertificateFeatureReplay.Part138
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4480_0_0j0 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t0
private theorem n4480_0_0j1 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t1
private theorem n4480_0_0j2 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t2
private theorem n4480_0_0j3 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t3
private theorem n4480_0_0j5 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t5
private theorem n4480_0_0j6 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4480_0_0v (fun _ => activeSpan127) n4480_0_0t6
private theorem n4480_0_0j7 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t7
private theorem n4480_0_0j8 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t8
private theorem n4480_0_0j9 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4480_0_0v (by simp) n4480_0_0t9
private theorem n4480_0_0j4 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4480_valid endpointValue4481_valid endpointPass4480_4
private theorem n4480_0_0j10 : SpanFeatureComponent (atomOwner ⟨4480,by decide⟩) 127 (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4480_valid endpointValue4481_valid endpointPass4480_10
theorem atomReplay4480 : Numerics.SpanFeatureBounds (atomOwner ⟨4480,by decide⟩) (atomSpan ⟨4480,by decide⟩) (atomLeft ⟨4480,by decide⟩) (atomRight ⟨4480,by decide⟩) := by
  have hs : atomSpan ⟨4480,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4480,by decide⟩ = (⟨3604421521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4480,by decide⟩ = (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4480_0_0j0
  · exact n4480_0_0j1
  · exact n4480_0_0j2
  · exact n4480_0_0j3
  · exact n4480_0_0j4
  · exact n4480_0_0j5
  · exact n4480_0_0j6
  · exact n4480_0_0j7
  · exact n4480_0_0j8
  · exact n4480_0_0j9
  · exact n4480_0_0j10
private theorem n4481_0_0j0 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t0
private theorem n4481_0_0j1 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t1
private theorem n4481_0_0j2 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t2
private theorem n4481_0_0j3 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t3
private theorem n4481_0_0j5 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t5
private theorem n4481_0_0j6 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4481_0_0v (fun _ => activeSpan127) n4481_0_0t6
private theorem n4481_0_0j7 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t7
private theorem n4481_0_0j8 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t8
private theorem n4481_0_0j9 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4481_0_0v (by simp) n4481_0_0t9
private theorem n4481_0_0j4 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4481_valid endpointValue4482_valid endpointPass4481_4
private theorem n4481_0_0j10 : SpanFeatureComponent (atomOwner ⟨4481,by decide⟩) 127 (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) (⟨32593,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4481_valid endpointValue4482_valid endpointPass4481_10
theorem atomReplay4481 : Numerics.SpanFeatureBounds (atomOwner ⟨4481,by decide⟩) (atomSpan ⟨4481,by decide⟩) (atomLeft ⟨4481,by decide⟩) (atomRight ⟨4481,by decide⟩) := by
  have hs : atomSpan ⟨4481,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4481,by decide⟩ = (⟨28835786017,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4481,by decide⟩ = (⟨32593,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4481_0_0j0
  · exact n4481_0_0j1
  · exact n4481_0_0j2
  · exact n4481_0_0j3
  · exact n4481_0_0j4
  · exact n4481_0_0j5
  · exact n4481_0_0j6
  · exact n4481_0_0j7
  · exact n4481_0_0j8
  · exact n4481_0_0j9
  · exact n4481_0_0j10
private theorem n4482_0_0j0 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t0
private theorem n4482_0_0j1 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t1
private theorem n4482_0_0j2 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t2
private theorem n4482_0_0j3 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t3
private theorem n4482_0_0j5 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t5
private theorem n4482_0_0j6 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4482_0_0v (fun _ => activeSpan127) n4482_0_0t6
private theorem n4482_0_0j7 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t7
private theorem n4482_0_0j8 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t8
private theorem n4482_0_0j9 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4482_0_0v (by simp) n4482_0_0t9
private theorem n4482_0_0j4 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4482_valid endpointValue4483_valid endpointPass4482_4
private theorem n4482_0_0j10 : SpanFeatureComponent (atomOwner ⟨4482,by decide⟩) 127 (⟨32593,51200,by decide,by decide⟩ : ℚ) (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4482_valid endpointValue4483_valid endpointPass4482_10
theorem atomReplay4482 : Numerics.SpanFeatureBounds (atomOwner ⟨4482,by decide⟩) (atomSpan ⟨4482,by decide⟩) (atomLeft ⟨4482,by decide⟩) (atomRight ⟨4482,by decide⟩) := by
  have hs : atomSpan ⟨4482,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4482,by decide⟩ = (⟨32593,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4482,by decide⟩ = (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4482_0_0j0
  · exact n4482_0_0j1
  · exact n4482_0_0j2
  · exact n4482_0_0j3
  · exact n4482_0_0j4
  · exact n4482_0_0j5
  · exact n4482_0_0j6
  · exact n4482_0_0j7
  · exact n4482_0_0j8
  · exact n4482_0_0j9
  · exact n4482_0_0j10
private theorem n4483_0_0j0 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t0
private theorem n4483_0_0j1 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t1
private theorem n4483_0_0j2 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t2
private theorem n4483_0_0j3 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t3
private theorem n4483_0_0j5 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t5
private theorem n4483_0_0j6 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4483_0_0v (fun _ => activeSpan127) n4483_0_0t6
private theorem n4483_0_0j7 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t7
private theorem n4483_0_0j8 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t8
private theorem n4483_0_0j9 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4483_0_0v (by simp) n4483_0_0t9
private theorem n4483_0_0j4 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4483_valid endpointValue4484_valid endpointPass4483_4
private theorem n4483_0_0j10 : SpanFeatureComponent (atomOwner ⟨4483,by decide⟩) 127 (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4483_valid endpointValue4484_valid endpointPass4483_10
theorem atomReplay4483 : Numerics.SpanFeatureBounds (atomOwner ⟨4483,by decide⟩) (atomSpan ⟨4483,by decide⟩) (atomLeft ⟨4483,by decide⟩) (atomRight ⟨4483,by decide⟩) := by
  have hs : atomSpan ⟨4483,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4483,by decide⟩ = (⟨5767323091,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4483,by decide⟩ = (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4483_0_0j0
  · exact n4483_0_0j1
  · exact n4483_0_0j2
  · exact n4483_0_0j3
  · exact n4483_0_0j4
  · exact n4483_0_0j5
  · exact n4483_0_0j6
  · exact n4483_0_0j7
  · exact n4483_0_0j8
  · exact n4483_0_0j9
  · exact n4483_0_0j10
private theorem n4484_0_0j0 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t0
private theorem n4484_0_0j1 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t1
private theorem n4484_0_0j2 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t2
private theorem n4484_0_0j3 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t3
private theorem n4484_0_0j5 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t5
private theorem n4484_0_0j6 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4484_0_0v (fun _ => activeSpan127) n4484_0_0t6
private theorem n4484_0_0j7 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t7
private theorem n4484_0_0j8 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t8
private theorem n4484_0_0j9 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4484_0_0v (by simp) n4484_0_0t9
private theorem n4484_0_0j4 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4484_valid endpointValue4485_valid endpointPass4484_4
private theorem n4484_0_0j10 : SpanFeatureComponent (atomOwner ⟨4484,by decide⟩) 127 (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4484_valid endpointValue4485_valid endpointPass4484_10
theorem atomReplay4484 : Numerics.SpanFeatureBounds (atomOwner ⟨4484,by decide⟩) (atomSpan ⟨4484,by decide⟩) (atomLeft ⟨4484,by decide⟩) (atomRight ⟨4484,by decide⟩) := by
  have hs : atomSpan ⟨4484,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4484,by decide⟩ = (⟨3604628879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4484,by decide⟩ = (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4484_0_0j0
  · exact n4484_0_0j1
  · exact n4484_0_0j2
  · exact n4484_0_0j3
  · exact n4484_0_0j4
  · exact n4484_0_0j5
  · exact n4484_0_0j6
  · exact n4484_0_0j7
  · exact n4484_0_0j8
  · exact n4484_0_0j9
  · exact n4484_0_0j10
private theorem n4485_0_0j0 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t0
private theorem n4485_0_0j1 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t1
private theorem n4485_0_0j2 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t2
private theorem n4485_0_0j3 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t3
private theorem n4485_0_0j5 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t5
private theorem n4485_0_0j6 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4485_0_0v (fun _ => activeSpan127) n4485_0_0t6
private theorem n4485_0_0j7 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t7
private theorem n4485_0_0j8 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t8
private theorem n4485_0_0j9 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4485_0_0v (by simp) n4485_0_0t9
private theorem n4485_0_0j4 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4485_valid endpointValue4486_valid endpointPass4485_4
private theorem n4485_0_0j10 : SpanFeatureComponent (atomOwner ⟨4485,by decide⟩) 127 (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) (⟨450591623,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4485_valid endpointValue4486_valid endpointPass4485_10
theorem atomReplay4485 : Numerics.SpanFeatureBounds (atomOwner ⟨4485,by decide⟩) (atomSpan ⟨4485,by decide⟩) (atomLeft ⟨4485,by decide⟩) (atomRight ⟨4485,by decide⟩) := by
  have hs : atomSpan ⟨4485,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4485,by decide⟩ = (⟨1068053599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4485,by decide⟩ = (⟨450591623,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4485_0_0j0
  · exact n4485_0_0j1
  · exact n4485_0_0j2
  · exact n4485_0_0j3
  · exact n4485_0_0j4
  · exact n4485_0_0j5
  · exact n4485_0_0j6
  · exact n4485_0_0j7
  · exact n4485_0_0j8
  · exact n4485_0_0j9
  · exact n4485_0_0j10
private theorem n4486_0_0j0 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t0
private theorem n4486_0_0j1 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t1
private theorem n4486_0_0j2 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t2
private theorem n4486_0_0j3 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t3
private theorem n4486_0_0j5 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t5
private theorem n4486_0_0j6 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4486_0_0v (fun _ => activeSpan127) n4486_0_0t6
private theorem n4486_0_0j7 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t7
private theorem n4486_0_0j8 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t8
private theorem n4486_0_0j9 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4486_0_0v (by simp) n4486_0_0t9
private theorem n4486_0_0j4 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4486_valid endpointValue4487_valid endpointPass4486_4
private theorem n4486_0_0j10 : SpanFeatureComponent (atomOwner ⟨4486,by decide⟩) 127 (⟨450591623,707788800,by decide,by decide⟩ : ℚ) (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4486_valid endpointValue4487_valid endpointPass4486_10
theorem atomReplay4486 : Numerics.SpanFeatureBounds (atomOwner ⟨4486,by decide⟩) (atomSpan ⟨4486,by decide⟩) (atomLeft ⟨4486,by decide⟩) (atomRight ⟨4486,by decide⟩) := by
  have hs : atomSpan ⟨4486,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4486,by decide⟩ = (⟨450591623,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4486,by decide⟩ = (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4486_0_0j0
  · exact n4486_0_0j1
  · exact n4486_0_0j2
  · exact n4486_0_0j3
  · exact n4486_0_0j4
  · exact n4486_0_0j5
  · exact n4486_0_0j6
  · exact n4486_0_0j7
  · exact n4486_0_0j8
  · exact n4486_0_0j9
  · exact n4486_0_0j10
private theorem n4487_0_0j0 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t0
private theorem n4487_0_0j1 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t1
private theorem n4487_0_0j2 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t2
private theorem n4487_0_0j3 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t3
private theorem n4487_0_0j5 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t5
private theorem n4487_0_0j6 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4487_0_0v (fun _ => activeSpan127) n4487_0_0t6
private theorem n4487_0_0j7 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t7
private theorem n4487_0_0j8 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t8
private theorem n4487_0_0j9 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4487_0_0v (by simp) n4487_0_0t9
private theorem n4487_0_0j4 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4487_valid endpointValue4488_valid endpointPass4487_4
private theorem n4487_0_0j10 : SpanFeatureComponent (atomOwner ⟨4487,by decide⟩) 127 (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) (⟨26702499,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4487_valid endpointValue4488_valid endpointPass4487_10
theorem atomReplay4487 : Numerics.SpanFeatureBounds (atomOwner ⟨4487,by decide⟩) (atomSpan ⟨4487,by decide⟩) (atomLeft ⟨4487,by decide⟩) (atomRight ⟨4487,by decide⟩) := by
  have hs : atomSpan ⟨4487,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4487,by decide⟩ = (⟨28838281123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4487,by decide⟩ = (⟨26702499,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4487_0_0j0
  · exact n4487_0_0j1
  · exact n4487_0_0j2
  · exact n4487_0_0j3
  · exact n4487_0_0j4
  · exact n4487_0_0j5
  · exact n4487_0_0j6
  · exact n4487_0_0j7
  · exact n4487_0_0j8
  · exact n4487_0_0j9
  · exact n4487_0_0j10
private theorem n4488_0_0j0 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t0
private theorem n4488_0_0j1 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t1
private theorem n4488_0_0j2 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t2
private theorem n4488_0_0j3 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t3
private theorem n4488_0_0j5 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t5
private theorem n4488_0_0j6 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4488_0_0v (fun _ => activeSpan127) n4488_0_0t6
private theorem n4488_0_0j7 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t7
private theorem n4488_0_0j8 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t8
private theorem n4488_0_0j9 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4488_0_0v (by simp) n4488_0_0t9
private theorem n4488_0_0j4 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4488_valid endpointValue4489_valid endpointPass4488_4
private theorem n4488_0_0j10 : SpanFeatureComponent (atomOwner ⟨4488,by decide⟩) 127 (⟨26702499,41943040,by decide,by decide⟩ : ℚ) (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4488_valid endpointValue4489_valid endpointPass4488_10
theorem atomReplay4488 : Numerics.SpanFeatureBounds (atomOwner ⟨4488,by decide⟩) (atomSpan ⟨4488,by decide⟩) (atomLeft ⟨4488,by decide⟩) (atomRight ⟨4488,by decide⟩) := by
  have hs : atomSpan ⟨4488,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4488,by decide⟩ = (⟨26702499,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4488,by decide⟩ = (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4488_0_0j0
  · exact n4488_0_0j1
  · exact n4488_0_0j2
  · exact n4488_0_0j3
  · exact n4488_0_0j4
  · exact n4488_0_0j5
  · exact n4488_0_0j6
  · exact n4488_0_0j7
  · exact n4488_0_0j8
  · exact n4488_0_0j9
  · exact n4488_0_0j10
private theorem n4489_0_0j0 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t0
private theorem n4489_0_0j1 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t1
private theorem n4489_0_0j2 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t2
private theorem n4489_0_0j3 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t3
private theorem n4489_0_0j5 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t5
private theorem n4489_0_0j6 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4489_0_0v (fun _ => activeSpan127) n4489_0_0t6
private theorem n4489_0_0j7 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t7
private theorem n4489_0_0j8 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t8
private theorem n4489_0_0j9 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4489_0_0v (by simp) n4489_0_0t9
private theorem n4489_0_0j4 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4489_valid endpointValue4490_valid endpointPass4489_4
private theorem n4489_0_0j10 : SpanFeatureComponent (atomOwner ⟨4489,by decide⟩) 127 (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) (⟨56327219,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4489_valid endpointValue4490_valid endpointPass4489_10
theorem atomReplay4489 : Numerics.SpanFeatureBounds (atomOwner ⟨4489,by decide⟩) (atomSpan ⟨4489,by decide⟩) (atomLeft ⟨4489,by decide⟩) (atomRight ⟨4489,by decide⟩) := by
  have hs : atomSpan ⟨4489,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4489,by decide⟩ = (⟨28839117257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4489,by decide⟩ = (⟨56327219,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4489_0_0j0
  · exact n4489_0_0j1
  · exact n4489_0_0j2
  · exact n4489_0_0j3
  · exact n4489_0_0j4
  · exact n4489_0_0j5
  · exact n4489_0_0j6
  · exact n4489_0_0j7
  · exact n4489_0_0j8
  · exact n4489_0_0j9
  · exact n4489_0_0j10
private theorem n4490_0_0j0 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t0
private theorem n4490_0_0j1 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t1
private theorem n4490_0_0j2 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t2
private theorem n4490_0_0j3 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t3
private theorem n4490_0_0j5 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t5
private theorem n4490_0_0j6 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4490_0_0v (fun _ => activeSpan127) n4490_0_0t6
private theorem n4490_0_0j7 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t7
private theorem n4490_0_0j8 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t8
private theorem n4490_0_0j9 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4490_0_0v (by simp) n4490_0_0t9
private theorem n4490_0_0j4 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4490_valid endpointValue4491_valid endpointPass4490_4
private theorem n4490_0_0j10 : SpanFeatureComponent (atomOwner ⟨4490,by decide⟩) 127 (⟨56327219,88473600,by decide,by decide⟩ : ℚ) (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4490_valid endpointValue4491_valid endpointPass4490_10
theorem atomReplay4490 : Numerics.SpanFeatureBounds (atomOwner ⟨4490,by decide⟩) (atomSpan ⟨4490,by decide⟩) (atomLeft ⟨4490,by decide⟩) (atomRight ⟨4490,by decide⟩) := by
  have hs : atomSpan ⟨4490,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4490,by decide⟩ = (⟨56327219,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4490,by decide⟩ = (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4490_0_0j0
  · exact n4490_0_0j1
  · exact n4490_0_0j2
  · exact n4490_0_0j3
  · exact n4490_0_0j4
  · exact n4490_0_0j5
  · exact n4490_0_0j6
  · exact n4490_0_0j7
  · exact n4490_0_0j8
  · exact n4490_0_0j9
  · exact n4490_0_0j10
private theorem n4491_0_0j0 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t0
private theorem n4491_0_0j1 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t1
private theorem n4491_0_0j2 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t2
private theorem n4491_0_0j3 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t3
private theorem n4491_0_0j5 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t5
private theorem n4491_0_0j6 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4491_0_0v (fun _ => activeSpan127) n4491_0_0t6
private theorem n4491_0_0j7 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t7
private theorem n4491_0_0j8 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t8
private theorem n4491_0_0j9 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4491_0_0v (by simp) n4491_0_0t9
private theorem n4491_0_0j4 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4491_valid endpointValue4492_valid endpointPass4491_4
private theorem n4491_0_0j10 : SpanFeatureComponent (atomOwner ⟨4491,by decide⟩) 127 (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4491_valid endpointValue4492_valid endpointPass4491_10
theorem atomReplay4491 : Numerics.SpanFeatureBounds (atomOwner ⟨4491,by decide⟩) (atomSpan ⟨4491,by decide⟩) (atomLeft ⟨4491,by decide⟩) (atomRight ⟨4491,by decide⟩) := by
  have hs : atomSpan ⟨4491,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4491,by decide⟩ = (⟨1068146501,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4491,by decide⟩ = (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4491_0_0j0
  · exact n4491_0_0j1
  · exact n4491_0_0j2
  · exact n4491_0_0j3
  · exact n4491_0_0j4
  · exact n4491_0_0j5
  · exact n4491_0_0j6
  · exact n4491_0_0j7
  · exact n4491_0_0j8
  · exact n4491_0_0j9
  · exact n4491_0_0j10
private theorem n4492_0_0j0 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t0
private theorem n4492_0_0j1 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t1
private theorem n4492_0_0j2 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t2
private theorem n4492_0_0j3 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t3
private theorem n4492_0_0j5 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t5
private theorem n4492_0_0j6 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4492_0_0v (fun _ => activeSpan127) n4492_0_0t6
private theorem n4492_0_0j7 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t7
private theorem n4492_0_0j8 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t8
private theorem n4492_0_0j9 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4492_0_0v (by simp) n4492_0_0t9
private theorem n4492_0_0j4 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4492_valid endpointValue4493_valid endpointPass4492_4
private theorem n4492_0_0j10 : SpanFeatureComponent (atomOwner ⟨4492,by decide⟩) 127 (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4492_valid endpointValue4493_valid endpointPass4492_10
theorem atomReplay4492 : Numerics.SpanFeatureBounds (atomOwner ⟨4492,by decide⟩) (atomSpan ⟨4492,by decide⟩) (atomLeft ⟨4492,by decide⟩) (atomRight ⟨4492,by decide⟩) := by
  have hs : atomSpan ⟨4492,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4492,by decide⟩ = (⟨3605046931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4492,by decide⟩ = (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4492_0_0j0
  · exact n4492_0_0j1
  · exact n4492_0_0j2
  · exact n4492_0_0j3
  · exact n4492_0_0j4
  · exact n4492_0_0j5
  · exact n4492_0_0j6
  · exact n4492_0_0j7
  · exact n4492_0_0j8
  · exact n4492_0_0j9
  · exact n4492_0_0j10
private theorem n4493_0_0j0 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t0
private theorem n4493_0_0j1 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t1
private theorem n4493_0_0j2 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t2
private theorem n4493_0_0j3 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t3
private theorem n4493_0_0j5 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t5
private theorem n4493_0_0j6 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4493_0_0v (fun _ => activeSpan127) n4493_0_0t6
private theorem n4493_0_0j7 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t7
private theorem n4493_0_0j8 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t8
private theorem n4493_0_0j9 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4493_0_0v (by simp) n4493_0_0t9
private theorem n4493_0_0j4 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4493_valid endpointValue4494_valid endpointPass4493_4
private theorem n4493_0_0j10 : SpanFeatureComponent (atomOwner ⟨4493,by decide⟩) 127 (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) (⟨16690519,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4493_valid endpointValue4494_valid endpointPass4493_10
theorem atomReplay4493 : Numerics.SpanFeatureBounds (atomOwner ⟨4493,by decide⟩) (atomSpan ⟨4493,by decide⟩) (atomLeft ⟨4493,by decide⟩) (atomRight ⟨4493,by decide⟩) := by
  have hs : atomSpan ⟨4493,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4493,by decide⟩ = (⟨5768159177,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4493,by decide⟩ = (⟨16690519,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4493_0_0j0
  · exact n4493_0_0j1
  · exact n4493_0_0j2
  · exact n4493_0_0j3
  · exact n4493_0_0j4
  · exact n4493_0_0j5
  · exact n4493_0_0j6
  · exact n4493_0_0j7
  · exact n4493_0_0j8
  · exact n4493_0_0j9
  · exact n4493_0_0j10
private theorem n4494_0_0j0 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t0
private theorem n4494_0_0j1 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t1
private theorem n4494_0_0j2 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t2
private theorem n4494_0_0j3 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t3
private theorem n4494_0_0j5 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t5
private theorem n4494_0_0j6 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4494_0_0v (fun _ => activeSpan127) n4494_0_0t6
private theorem n4494_0_0j7 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t7
private theorem n4494_0_0j8 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t8
private theorem n4494_0_0j9 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4494_0_0v (by simp) n4494_0_0t9
private theorem n4494_0_0j4 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4494_valid endpointValue4495_valid endpointPass4494_4
private theorem n4494_0_0j10 : SpanFeatureComponent (atomOwner ⟨4494,by decide⟩) 127 (⟨16690519,26214400,by decide,by decide⟩ : ℚ) (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4494_valid endpointValue4495_valid endpointPass4494_10
theorem atomReplay4494 : Numerics.SpanFeatureBounds (atomOwner ⟨4494,by decide⟩) (atomSpan ⟨4494,by decide⟩) (atomLeft ⟨4494,by decide⟩) (atomRight ⟨4494,by decide⟩) := by
  have hs : atomSpan ⟨4494,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4494,by decide⟩ = (⟨16690519,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4494,by decide⟩ = (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4494_0_0j0
  · exact n4494_0_0j1
  · exact n4494_0_0j2
  · exact n4494_0_0j3
  · exact n4494_0_0j4
  · exact n4494_0_0j5
  · exact n4494_0_0j6
  · exact n4494_0_0j7
  · exact n4494_0_0j8
  · exact n4494_0_0j9
  · exact n4494_0_0j10
private theorem n4495_0_0j0 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t0
private theorem n4495_0_0j1 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t1
private theorem n4495_0_0j2 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t2
private theorem n4495_0_0j3 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t3
private theorem n4495_0_0j5 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t5
private theorem n4495_0_0j6 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4495_0_0v (fun _ => activeSpan127) n4495_0_0t6
private theorem n4495_0_0j7 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t7
private theorem n4495_0_0j8 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t8
private theorem n4495_0_0j9 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4495_0_0v (by simp) n4495_0_0t9
private theorem n4495_0_0j4 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4495_valid endpointValue4496_valid endpointPass4495_4
private theorem n4495_0_0j10 : SpanFeatureComponent (atomOwner ⟨4495,by decide⟩) 127 (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4495_valid endpointValue4496_valid endpointPass4495_10
theorem atomReplay4495 : Numerics.SpanFeatureBounds (atomOwner ⟨4495,by decide⟩) (atomSpan ⟨4495,by decide⟩) (atomLeft ⟨4495,by decide⟩) (atomRight ⟨4495,by decide⟩) := by
  have hs : atomSpan ⟨4495,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4495,by decide⟩ = (⟨28841638283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4495,by decide⟩ = (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4495_0_0j0
  · exact n4495_0_0j1
  · exact n4495_0_0j2
  · exact n4495_0_0j3
  · exact n4495_0_0j4
  · exact n4495_0_0j5
  · exact n4495_0_0j6
  · exact n4495_0_0j7
  · exact n4495_0_0j8
  · exact n4495_0_0j9
  · exact n4495_0_0j10
private theorem n4496_0_0j0 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t0
private theorem n4496_0_0j1 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t1
private theorem n4496_0_0j2 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t2
private theorem n4496_0_0j3 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t3
private theorem n4496_0_0j5 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t5
private theorem n4496_0_0j6 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4496_0_0v (fun _ => activeSpan127) n4496_0_0t6
private theorem n4496_0_0j7 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t7
private theorem n4496_0_0j8 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t8
private theorem n4496_0_0j9 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4496_0_0v (by simp) n4496_0_0t9
private theorem n4496_0_0j4 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4496_valid endpointValue4497_valid endpointPass4496_4
private theorem n4496_0_0j10 : SpanFeatureComponent (atomOwner ⟨4496,by decide⟩) 127 (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4496_valid endpointValue4497_valid endpointPass4496_10
theorem atomReplay4496 : Numerics.SpanFeatureBounds (atomOwner ⟨4496,by decide⟩) (atomSpan ⟨4496,by decide⟩) (atomLeft ⟨4496,by decide⟩) (atomRight ⟨4496,by decide⟩) := by
  have hs : atomSpan ⟨4496,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4496,by decide⟩ = (⟨3605257529,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4496,by decide⟩ = (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4496_0_0j0
  · exact n4496_0_0j1
  · exact n4496_0_0j2
  · exact n4496_0_0j3
  · exact n4496_0_0j4
  · exact n4496_0_0j5
  · exact n4496_0_0j6
  · exact n4496_0_0j7
  · exact n4496_0_0j8
  · exact n4496_0_0j9
  · exact n4496_0_0j10
private theorem n4497_0_0j0 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t0
private theorem n4497_0_0j1 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t1
private theorem n4497_0_0j2 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t2
private theorem n4497_0_0j3 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t3
private theorem n4497_0_0j5 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t5
private theorem n4497_0_0j6 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4497_0_0v (fun _ => activeSpan127) n4497_0_0t6
private theorem n4497_0_0j7 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t7
private theorem n4497_0_0j8 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t8
private theorem n4497_0_0j9 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4497_0_0v (by simp) n4497_0_0t9
private theorem n4497_0_0j4 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4497_valid endpointValue4498_valid endpointPass4497_4
private theorem n4497_0_0j10 : SpanFeatureComponent (atomOwner ⟨4497,by decide⟩) 127 (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) (⟨281669,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4497_valid endpointValue4498_valid endpointPass4497_10
theorem atomReplay4497 : Numerics.SpanFeatureBounds (atomOwner ⟨4497,by decide⟩) (atomSpan ⟨4497,by decide⟩) (atomLeft ⟨4497,by decide⟩) (atomRight ⟨4497,by decide⟩) := by
  have hs : atomSpan ⟨4497,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4497,by decide⟩ = (⟨1068240099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4497,by decide⟩ = (⟨281669,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4497_0_0j0
  · exact n4497_0_0j1
  · exact n4497_0_0j2
  · exact n4497_0_0j3
  · exact n4497_0_0j4
  · exact n4497_0_0j5
  · exact n4497_0_0j6
  · exact n4497_0_0j7
  · exact n4497_0_0j8
  · exact n4497_0_0j9
  · exact n4497_0_0j10
private theorem n4498_0_0j0 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t0
private theorem n4498_0_0j1 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t1
private theorem n4498_0_0j2 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t2
private theorem n4498_0_0j3 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t3
private theorem n4498_0_0j5 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t5
private theorem n4498_0_0j6 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4498_0_0v (fun _ => activeSpan127) n4498_0_0t6
private theorem n4498_0_0j7 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t7
private theorem n4498_0_0j8 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t8
private theorem n4498_0_0j9 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4498_0_0v (by simp) n4498_0_0t9
private theorem n4498_0_0j4 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4498_valid endpointValue4499_valid endpointPass4498_4
private theorem n4498_0_0j10 : SpanFeatureComponent (atomOwner ⟨4498,by decide⟩) 127 (⟨281669,442368,by decide,by decide⟩ : ℚ) (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4498_valid endpointValue4499_valid endpointPass4498_10
theorem atomReplay4498 : Numerics.SpanFeatureBounds (atomOwner ⟨4498,by decide⟩) (atomSpan ⟨4498,by decide⟩) (atomLeft ⟨4498,by decide⟩) (atomRight ⟨4498,by decide⟩) := by
  have hs : atomSpan ⟨4498,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4498,by decide⟩ = (⟨281669,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4498,by decide⟩ = (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4498_0_0j0
  · exact n4498_0_0j1
  · exact n4498_0_0j2
  · exact n4498_0_0j3
  · exact n4498_0_0j4
  · exact n4498_0_0j5
  · exact n4498_0_0j6
  · exact n4498_0_0j7
  · exact n4498_0_0j8
  · exact n4498_0_0j9
  · exact n4498_0_0j10
private theorem n4499_0_0j0 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t0
private theorem n4499_0_0j1 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t1
private theorem n4499_0_0j2 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t2
private theorem n4499_0_0j3 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t3
private theorem n4499_0_0j5 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t5
private theorem n4499_0_0j6 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4499_0_0v (fun _ => activeSpan127) n4499_0_0t6
private theorem n4499_0_0j7 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t7
private theorem n4499_0_0j8 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t8
private theorem n4499_0_0j9 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4499_0_0v (by simp) n4499_0_0t9
private theorem n4499_0_0j4 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4499_valid endpointValue4500_valid endpointPass4499_4
private theorem n4499_0_0j10 : SpanFeatureComponent (atomOwner ⟨4499,by decide⟩) 127 (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) (⟨133535893,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4499_valid endpointValue4500_valid endpointPass4499_10
theorem atomReplay4499 : Numerics.SpanFeatureBounds (atomOwner ⟨4499,by decide⟩) (atomSpan ⟨4499,by decide⟩) (atomLeft ⟨4499,by decide⟩) (atomRight ⟨4499,by decide⟩) := by
  have hs : atomSpan ⟨4499,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4499,by decide⟩ = (⟨28843329007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4499,by decide⟩ = (⟨133535893,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4499_0_0j0
  · exact n4499_0_0j1
  · exact n4499_0_0j2
  · exact n4499_0_0j3
  · exact n4499_0_0j4
  · exact n4499_0_0j5
  · exact n4499_0_0j6
  · exact n4499_0_0j7
  · exact n4499_0_0j8
  · exact n4499_0_0j9
  · exact n4499_0_0j10
private theorem n4500_0_0j0 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t0
private theorem n4500_0_0j1 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t1
private theorem n4500_0_0j2 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t2
private theorem n4500_0_0j3 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t3
private theorem n4500_0_0j5 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t5
private theorem n4500_0_0j6 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4500_0_0v (fun _ => activeSpan127) n4500_0_0t6
private theorem n4500_0_0j7 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t7
private theorem n4500_0_0j8 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t8
private theorem n4500_0_0j9 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4500_0_0v (by simp) n4500_0_0t9
private theorem n4500_0_0j4 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4500_valid endpointValue4501_valid endpointPass4500_4
private theorem n4500_0_0j10 : SpanFeatureComponent (atomOwner ⟨4500,by decide⟩) 127 (⟨133535893,209715200,by decide,by decide⟩ : ℚ) (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4500_valid endpointValue4501_valid endpointPass4500_10
theorem atomReplay4500 : Numerics.SpanFeatureBounds (atomOwner ⟨4500,by decide⟩) (atomSpan ⟨4500,by decide⟩) (atomLeft ⟨4500,by decide⟩) (atomRight ⟨4500,by decide⟩) := by
  have hs : atomSpan ⟨4500,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4500,by decide⟩ = (⟨133535893,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4500,by decide⟩ = (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4500_0_0j0
  · exact n4500_0_0j1
  · exact n4500_0_0j2
  · exact n4500_0_0j3
  · exact n4500_0_0j4
  · exact n4500_0_0j5
  · exact n4500_0_0j6
  · exact n4500_0_0j7
  · exact n4500_0_0j8
  · exact n4500_0_0j9
  · exact n4500_0_0j10
private theorem n4501_0_0j0 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t0
private theorem n4501_0_0j1 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t1
private theorem n4501_0_0j2 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t2
private theorem n4501_0_0j3 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t3
private theorem n4501_0_0j5 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t5
private theorem n4501_0_0j6 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4501_0_0v (fun _ => activeSpan127) n4501_0_0t6
private theorem n4501_0_0j7 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t7
private theorem n4501_0_0j8 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t8
private theorem n4501_0_0j9 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4501_0_0v (by simp) n4501_0_0t9
private theorem n4501_0_0j4 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4501_valid endpointValue4502_valid endpointPass4501_4
private theorem n4501_0_0j10 : SpanFeatureComponent (atomOwner ⟨4501,by decide⟩) 127 (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) (⟨450696907,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4501_valid endpointValue4502_valid endpointPass4501_10
theorem atomReplay4501 : Numerics.SpanFeatureBounds (atomOwner ⟨4501,by decide⟩) (atomSpan ⟨4501,by decide⟩) (atomLeft ⟨4501,by decide⟩) (atomRight ⟨4501,by decide⟩) := by
  have hs : atomSpan ⟨4501,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4501,by decide⟩ = (⟨28844177237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4501,by decide⟩ = (⟨450696907,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4501_0_0j0
  · exact n4501_0_0j1
  · exact n4501_0_0j2
  · exact n4501_0_0j3
  · exact n4501_0_0j4
  · exact n4501_0_0j5
  · exact n4501_0_0j6
  · exact n4501_0_0j7
  · exact n4501_0_0j8
  · exact n4501_0_0j9
  · exact n4501_0_0j10
private theorem n4502_0_0j0 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t0
private theorem n4502_0_0j1 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t1
private theorem n4502_0_0j2 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t2
private theorem n4502_0_0j3 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t3
private theorem n4502_0_0j5 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t5
private theorem n4502_0_0j6 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4502_0_0v (fun _ => activeSpan127) n4502_0_0t6
private theorem n4502_0_0j7 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t7
private theorem n4502_0_0j8 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t8
private theorem n4502_0_0j9 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4502_0_0v (by simp) n4502_0_0t9
private theorem n4502_0_0j4 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4502_valid endpointValue4503_valid endpointPass4502_4
private theorem n4502_0_0j10 : SpanFeatureComponent (atomOwner ⟨4502,by decide⟩) 127 (⟨450696907,707788800,by decide,by decide⟩ : ℚ) (⟨213666869,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4502_valid endpointValue4503_valid endpointPass4502_10
theorem atomReplay4502 : Numerics.SpanFeatureBounds (atomOwner ⟨4502,by decide⟩) (atomSpan ⟨4502,by decide⟩) (atomLeft ⟨4502,by decide⟩) (atomRight ⟨4502,by decide⟩) := by
  have hs : atomSpan ⟨4502,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4502,by decide⟩ = (⟨450696907,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4502,by decide⟩ = (⟨213666869,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4502_0_0j0
  · exact n4502_0_0j1
  · exact n4502_0_0j2
  · exact n4502_0_0j3
  · exact n4502_0_0j4
  · exact n4502_0_0j5
  · exact n4502_0_0j6
  · exact n4502_0_0j7
  · exact n4502_0_0j8
  · exact n4502_0_0j9
  · exact n4502_0_0j10
private theorem n4503_0_0j0 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t0
private theorem n4503_0_0j1 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t1
private theorem n4503_0_0j2 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t2
private theorem n4503_0_0j3 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t3
private theorem n4503_0_0j5 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t5
private theorem n4503_0_0j6 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4503_0_0v (fun _ => activeSpan127) n4503_0_0t6
private theorem n4503_0_0j7 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t7
private theorem n4503_0_0j8 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t8
private theorem n4503_0_0j9 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4503_0_0v (by simp) n4503_0_0t9
private theorem n4503_0_0j4 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4503_valid endpointValue4504_valid endpointPass4503_4
private theorem n4503_0_0j10 : SpanFeatureComponent (atomOwner ⟨4503,by decide⟩) 127 (⟨213666869,335544320,by decide,by decide⟩ : ℚ) (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4503_valid endpointValue4504_valid endpointPass4503_10
theorem atomReplay4503 : Numerics.SpanFeatureBounds (atomOwner ⟨4503,by decide⟩) (atomSpan ⟨4503,by decide⟩) (atomLeft ⟨4503,by decide⟩) (atomRight ⟨4503,by decide⟩) := by
  have hs : atomSpan ⟨4503,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4503,by decide⟩ = (⟨213666869,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4503,by decide⟩ = (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4503_0_0j0
  · exact n4503_0_0j1
  · exact n4503_0_0j2
  · exact n4503_0_0j3
  · exact n4503_0_0j4
  · exact n4503_0_0j5
  · exact n4503_0_0j6
  · exact n4503_0_0j7
  · exact n4503_0_0j8
  · exact n4503_0_0j9
  · exact n4503_0_0j10
private theorem n4504_0_0j0 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t0
private theorem n4504_0_0j1 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t1
private theorem n4504_0_0j2 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t2
private theorem n4504_0_0j3 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t3
private theorem n4504_0_0j5 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t5
private theorem n4504_0_0j6 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4504_0_0v (fun _ => activeSpan127) n4504_0_0t6
private theorem n4504_0_0j7 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t7
private theorem n4504_0_0j8 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t8
private theorem n4504_0_0j9 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4504_0_0v (by simp) n4504_0_0t9
private theorem n4504_0_0j4 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4504_valid endpointValue4505_valid endpointPass4504_4
private theorem n4504_0_0j10 : SpanFeatureComponent (atomOwner ⟨4504,by decide⟩) 127 (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4504_valid endpointValue4505_valid endpointPass4504_10
theorem atomReplay4504 : Numerics.SpanFeatureBounds (atomOwner ⟨4504,by decide⟩) (atomSpan ⟨4504,by decide⟩) (atomLeft ⟨4504,by decide⟩) (atomRight ⟨4504,by decide⟩) := by
  have hs : atomSpan ⟨4504,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4504,by decide⟩ = (⟨3605681629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4504,by decide⟩ = (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4504_0_0j0
  · exact n4504_0_0j1
  · exact n4504_0_0j2
  · exact n4504_0_0j3
  · exact n4504_0_0j4
  · exact n4504_0_0j5
  · exact n4504_0_0j6
  · exact n4504_0_0j7
  · exact n4504_0_0j8
  · exact n4504_0_0j9
  · exact n4504_0_0j10
private theorem n4505_0_0j0 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t0
private theorem n4505_0_0j1 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t1
private theorem n4505_0_0j2 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t2
private theorem n4505_0_0j3 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t3
private theorem n4505_0_0j5 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t5
private theorem n4505_0_0j6 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4505_0_0v (fun _ => activeSpan127) n4505_0_0t6
private theorem n4505_0_0j7 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t7
private theorem n4505_0_0j8 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t8
private theorem n4505_0_0j9 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4505_0_0v (by simp) n4505_0_0t9
private theorem n4505_0_0j4 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4505_valid endpointValue4506_valid endpointPass4505_4
private theorem n4505_0_0j10 : SpanFeatureComponent (atomOwner ⟨4505,by decide⟩) 127 (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) (⟨2086683,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4505_valid endpointValue4506_valid endpointPass4505_10
theorem atomReplay4505 : Numerics.SpanFeatureBounds (atomOwner ⟨4505,by decide⟩) (atomSpan ⟨4505,by decide⟩) (atomLeft ⟨4505,by decide⟩) (atomRight ⟨4505,by decide⟩) := by
  have hs : atomSpan ⟨4505,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4505,by decide⟩ = (⟨28845879193,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4505,by decide⟩ = (⟨2086683,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4505_0_0j0
  · exact n4505_0_0j1
  · exact n4505_0_0j2
  · exact n4505_0_0j3
  · exact n4505_0_0j4
  · exact n4505_0_0j5
  · exact n4505_0_0j6
  · exact n4505_0_0j7
  · exact n4505_0_0j8
  · exact n4505_0_0j9
  · exact n4505_0_0j10
private theorem n4506_0_0j0 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t0
private theorem n4506_0_0j1 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t1
private theorem n4506_0_0j2 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t2
private theorem n4506_0_0j3 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t3
private theorem n4506_0_0j5 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t5
private theorem n4506_0_0j6 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4506_0_0v (fun _ => activeSpan127) n4506_0_0t6
private theorem n4506_0_0j7 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t7
private theorem n4506_0_0j8 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t8
private theorem n4506_0_0j9 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4506_0_0v (by simp) n4506_0_0t9
private theorem n4506_0_0j4 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4506_valid endpointValue4507_valid endpointPass4506_4
private theorem n4506_0_0j10 : SpanFeatureComponent (atomOwner ⟨4506,by decide⟩) 127 (⟨2086683,3276800,by decide,by decide⟩ : ℚ) (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4506_valid endpointValue4507_valid endpointPass4506_10
theorem atomReplay4506 : Numerics.SpanFeatureBounds (atomOwner ⟨4506,by decide⟩) (atomSpan ⟨4506,by decide⟩) (atomLeft ⟨4506,by decide⟩) (atomRight ⟨4506,by decide⟩) := by
  have hs : atomSpan ⟨4506,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4506,by decide⟩ = (⟨2086683,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4506,by decide⟩ = (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4506_0_0j0
  · exact n4506_0_0j1
  · exact n4506_0_0j2
  · exact n4506_0_0j3
  · exact n4506_0_0j4
  · exact n4506_0_0j5
  · exact n4506_0_0j6
  · exact n4506_0_0j7
  · exact n4506_0_0j8
  · exact n4506_0_0j9
  · exact n4506_0_0j10
private theorem n4507_0_0j0 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t0
private theorem n4507_0_0j1 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t1
private theorem n4507_0_0j2 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t2
private theorem n4507_0_0j3 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t3
private theorem n4507_0_0j5 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t5
private theorem n4507_0_0j6 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4507_0_0v (fun _ => activeSpan127) n4507_0_0t6
private theorem n4507_0_0j7 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t7
private theorem n4507_0_0j8 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t8
private theorem n4507_0_0j9 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4507_0_0v (by simp) n4507_0_0t9
private theorem n4507_0_0j4 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4507_valid endpointValue4508_valid endpointPass4507_4
private theorem n4507_0_0j10 : SpanFeatureComponent (atomOwner ⟨4507,by decide⟩) 127 (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4507_valid endpointValue4508_valid endpointPass4507_10
theorem atomReplay4507 : Numerics.SpanFeatureBounds (atomOwner ⟨4507,by decide⟩) (atomSpan ⟨4507,by decide⟩) (atomLeft ⟨4507,by decide⟩) (atomRight ⟨4507,by decide⟩) := by
  have hs : atomSpan ⟨4507,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4507,by decide⟩ = (⟨28846732823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4507,by decide⟩ = (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4507_0_0j0
  · exact n4507_0_0j1
  · exact n4507_0_0j2
  · exact n4507_0_0j3
  · exact n4507_0_0j4
  · exact n4507_0_0j5
  · exact n4507_0_0j6
  · exact n4507_0_0j7
  · exact n4507_0_0j8
  · exact n4507_0_0j9
  · exact n4507_0_0j10
private theorem n4508_0_0j0 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t0
private theorem n4508_0_0j1 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t1
private theorem n4508_0_0j2 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t2
private theorem n4508_0_0j3 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t3
private theorem n4508_0_0j5 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t5
private theorem n4508_0_0j6 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4508_0_0v (fun _ => activeSpan127) n4508_0_0t6
private theorem n4508_0_0j7 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t7
private theorem n4508_0_0j8 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t8
private theorem n4508_0_0j9 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4508_0_0v (by simp) n4508_0_0t9
private theorem n4508_0_0j4 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4508_valid endpointValue4509_valid endpointPass4508_4
private theorem n4508_0_0j10 : SpanFeatureComponent (atomOwner ⟨4508,by decide⟩) 127 (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4508_valid endpointValue4509_valid endpointPass4508_10
theorem atomReplay4508 : Numerics.SpanFeatureBounds (atomOwner ⟨4508,by decide⟩) (atomSpan ⟨4508,by decide⟩) (atomLeft ⟨4508,by decide⟩) (atomRight ⟨4508,by decide⟩) := by
  have hs : atomSpan ⟨4508,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4508,by decide⟩ = (⟨721179007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4508,by decide⟩ = (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4508_0_0j0
  · exact n4508_0_0j1
  · exact n4508_0_0j2
  · exact n4508_0_0j3
  · exact n4508_0_0j4
  · exact n4508_0_0j5
  · exact n4508_0_0j6
  · exact n4508_0_0j7
  · exact n4508_0_0j8
  · exact n4508_0_0j9
  · exact n4508_0_0j10
private theorem n4509_0_0j0 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t0
private theorem n4509_0_0j1 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t1
private theorem n4509_0_0j2 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t2
private theorem n4509_0_0j3 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t3
private theorem n4509_0_0j5 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t5
private theorem n4509_0_0j6 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4509_0_0v (fun _ => activeSpan127) n4509_0_0t6
private theorem n4509_0_0j7 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t7
private theorem n4509_0_0j8 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t8
private theorem n4509_0_0j9 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4509_0_0v (by simp) n4509_0_0t9
private theorem n4509_0_0j4 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4509_valid endpointValue4510_valid endpointPass4509_4
private theorem n4509_0_0j10 : SpanFeatureComponent (atomOwner ⟨4509,by decide⟩) 127 (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) (⟨450750257,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4509_valid endpointValue4510_valid endpointPass4509_10
theorem atomReplay4509 : Numerics.SpanFeatureBounds (atomOwner ⟨4509,by decide⟩) (atomSpan ⟨4509,by decide⟩) (atomLeft ⟨4509,by decide⟩) (atomRight ⟨4509,by decide⟩) := by
  have hs : atomSpan ⟨4509,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4509,by decide⟩ = (⟨1068429191,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4509,by decide⟩ = (⟨450750257,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4509_0_0j0
  · exact n4509_0_0j1
  · exact n4509_0_0j2
  · exact n4509_0_0j3
  · exact n4509_0_0j4
  · exact n4509_0_0j5
  · exact n4509_0_0j6
  · exact n4509_0_0j7
  · exact n4509_0_0j8
  · exact n4509_0_0j9
  · exact n4509_0_0j10
private theorem n4510_0_0j0 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t0
private theorem n4510_0_0j1 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t1
private theorem n4510_0_0j2 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t2
private theorem n4510_0_0j3 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t3
private theorem n4510_0_0j5 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t5
private theorem n4510_0_0j6 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4510_0_0v (fun _ => activeSpan127) n4510_0_0t6
private theorem n4510_0_0j7 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t7
private theorem n4510_0_0j8 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t8
private theorem n4510_0_0j9 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4510_0_0v (by simp) n4510_0_0t9
private theorem n4510_0_0j4 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4510_valid endpointValue4511_valid endpointPass4510_4
private theorem n4510_0_0j10 : SpanFeatureComponent (atomOwner ⟨4510,by decide⟩) 127 (⟨450750257,707788800,by decide,by decide⟩ : ℚ) (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4510_valid endpointValue4511_valid endpointPass4510_10
theorem atomReplay4510 : Numerics.SpanFeatureBounds (atomOwner ⟨4510,by decide⟩) (atomSpan ⟨4510,by decide⟩) (atomLeft ⟨4510,by decide⟩) (atomRight ⟨4510,by decide⟩) := by
  have hs : atomSpan ⟨4510,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4510,by decide⟩ = (⟨450750257,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4510,by decide⟩ = (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4510_0_0j0
  · exact n4510_0_0j1
  · exact n4510_0_0j2
  · exact n4510_0_0j3
  · exact n4510_0_0j4
  · exact n4510_0_0j5
  · exact n4510_0_0j6
  · exact n4510_0_0j7
  · exact n4510_0_0j8
  · exact n4510_0_0j9
  · exact n4510_0_0j10
private theorem n4511_0_0j0 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t0
private theorem n4511_0_0j1 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t1
private theorem n4511_0_0j2 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t2
private theorem n4511_0_0j3 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t3
private theorem n4511_0_0j5 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t5
private theorem n4511_0_0j6 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4511_0_0v (fun _ => activeSpan127) n4511_0_0t6
private theorem n4511_0_0j7 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t7
private theorem n4511_0_0j8 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t8
private theorem n4511_0_0j9 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4511_0_0v (by simp) n4511_0_0t9
private theorem n4511_0_0j4 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4511_valid endpointValue4512_valid endpointPass4511_4
private theorem n4511_0_0j10 : SpanFeatureComponent (atomOwner ⟨4511,by decide⟩) 127 (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) (⟨133559603,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4511_valid endpointValue4512_valid endpointPass4511_10
theorem atomReplay4511 : Numerics.SpanFeatureBounds (atomOwner ⟨4511,by decide⟩) (atomSpan ⟨4511,by decide⟩) (atomLeft ⟨4511,by decide⟩) (atomRight ⟨4511,by decide⟩) := by
  have hs : atomSpan ⟨4511,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4511,by decide⟩ = (⟨28848445147,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4511,by decide⟩ = (⟨133559603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4511_0_0j0
  · exact n4511_0_0j1
  · exact n4511_0_0j2
  · exact n4511_0_0j3
  · exact n4511_0_0j4
  · exact n4511_0_0j5
  · exact n4511_0_0j6
  · exact n4511_0_0j7
  · exact n4511_0_0j8
  · exact n4511_0_0j9
  · exact n4511_0_0j10

theorem replayPart140 : CoversIndices AtomReplayed 4480 4512 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4480 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4480
  · intro h
    exact atomReplay4481
  · intro h
    exact atomReplay4482
  · intro h
    exact atomReplay4483
  · intro h
    exact atomReplay4484
  · intro h
    exact atomReplay4485
  · intro h
    exact atomReplay4486
  · intro h
    exact atomReplay4487
  · intro h
    exact atomReplay4488
  · intro h
    exact atomReplay4489
  · intro h
    exact atomReplay4490
  · intro h
    exact atomReplay4491
  · intro h
    exact atomReplay4492
  · intro h
    exact atomReplay4493
  · intro h
    exact atomReplay4494
  · intro h
    exact atomReplay4495
  · intro h
    exact atomReplay4496
  · intro h
    exact atomReplay4497
  · intro h
    exact atomReplay4498
  · intro h
    exact atomReplay4499
  · intro h
    exact atomReplay4500
  · intro h
    exact atomReplay4501
  · intro h
    exact atomReplay4502
  · intro h
    exact atomReplay4503
  · intro h
    exact atomReplay4504
  · intro h
    exact atomReplay4505
  · intro h
    exact atomReplay4506
  · intro h
    exact atomReplay4507
  · intro h
    exact atomReplay4508
  · intro h
    exact atomReplay4509
  · intro h
    exact atomReplay4510
  · intro h
    exact atomReplay4511
end Frankl.CertificateFeature
