import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part135
import Frankl.CertificateFeatureReplay.Part133
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4320_0_0j0 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t0
private theorem n4320_0_0j1 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t1
private theorem n4320_0_0j2 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t2
private theorem n4320_0_0j3 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t3
private theorem n4320_0_0j5 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t5
private theorem n4320_0_0j6 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4320_0_0v (fun _ => activeSpan127) n4320_0_0t6
private theorem n4320_0_0j7 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t7
private theorem n4320_0_0j8 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t8
private theorem n4320_0_0j9 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4320_0_0v (by simp) n4320_0_0t9
private theorem n4320_0_0j4 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4320_valid endpointValue4321_valid endpointPass4320_4
private theorem n4320_0_0j10 : SpanFeatureComponent (atomOwner ⟨4320,by decide⟩) 127 (⟨133244563,209715200,by decide,by decide⟩ : ℚ) (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4320_valid endpointValue4321_valid endpointPass4320_10
theorem atomReplay4320 : Numerics.SpanFeatureBounds (atomOwner ⟨4320,by decide⟩) (atomSpan ⟨4320,by decide⟩) (atomLeft ⟨4320,by decide⟩) (atomRight ⟨4320,by decide⟩) := by
  have hs : atomSpan ⟨4320,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4320,by decide⟩ = (⟨133244563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4320,by decide⟩ = (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4320_0_0j0
  · exact n4320_0_0j1
  · exact n4320_0_0j2
  · exact n4320_0_0j3
  · exact n4320_0_0j4
  · exact n4320_0_0j5
  · exact n4320_0_0j6
  · exact n4320_0_0j7
  · exact n4320_0_0j8
  · exact n4320_0_0j9
  · exact n4320_0_0j10
private theorem n4321_0_0j0 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t0
private theorem n4321_0_0j1 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t1
private theorem n4321_0_0j2 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t2
private theorem n4321_0_0j3 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t3
private theorem n4321_0_0j5 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t5
private theorem n4321_0_0j6 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4321_0_0v (fun _ => activeSpan127) n4321_0_0t6
private theorem n4321_0_0j7 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t7
private theorem n4321_0_0j8 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t8
private theorem n4321_0_0j9 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4321_0_0v (by simp) n4321_0_0t9
private theorem n4321_0_0j4 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4321_valid endpointValue4322_valid endpointPass4321_4
private theorem n4321_0_0j10 : SpanFeatureComponent (atomOwner ⟨4321,by decide⟩) 127 (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) (⟨3431,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4321_valid endpointValue4322_valid endpointPass4321_10
theorem atomReplay4321 : Numerics.SpanFeatureBounds (atomOwner ⟨4321,by decide⟩) (atomSpan ⟨4321,by decide⟩) (atomLeft ⟨4321,by decide⟩) (atomRight ⟨4321,by decide⟩) := by
  have hs : atomSpan ⟨4321,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4321,by decide⟩ = (⟨28781069057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4321,by decide⟩ = (⟨3431,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4321_0_0j0
  · exact n4321_0_0j1
  · exact n4321_0_0j2
  · exact n4321_0_0j3
  · exact n4321_0_0j4
  · exact n4321_0_0j5
  · exact n4321_0_0j6
  · exact n4321_0_0j7
  · exact n4321_0_0j8
  · exact n4321_0_0j9
  · exact n4321_0_0j10
private theorem n4322_0_0j0 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t0
private theorem n4322_0_0j1 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t1
private theorem n4322_0_0j2 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t2
private theorem n4322_0_0j3 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t3
private theorem n4322_0_0j5 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t5
private theorem n4322_0_0j6 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4322_0_0v (fun _ => activeSpan127) n4322_0_0t6
private theorem n4322_0_0j7 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t7
private theorem n4322_0_0j8 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t8
private theorem n4322_0_0j9 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4322_0_0v (by simp) n4322_0_0t9
private theorem n4322_0_0j4 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4322_valid endpointValue4323_valid endpointPass4322_4
private theorem n4322_0_0j10 : SpanFeatureComponent (atomOwner ⟨4322,by decide⟩) 127 (⟨3431,5400,by decide,by decide⟩ : ℚ) (⟨42639349,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4322_valid endpointValue4323_valid endpointPass4322_10
theorem atomReplay4322 : Numerics.SpanFeatureBounds (atomOwner ⟨4322,by decide⟩) (atomSpan ⟨4322,by decide⟩) (atomLeft ⟨4322,by decide⟩) (atomRight ⟨4322,by decide⟩) := by
  have hs : atomSpan ⟨4322,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4322,by decide⟩ = (⟨3431,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4322,by decide⟩ = (⟨42639349,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4322_0_0j0
  · exact n4322_0_0j1
  · exact n4322_0_0j2
  · exact n4322_0_0j3
  · exact n4322_0_0j4
  · exact n4322_0_0j5
  · exact n4322_0_0j6
  · exact n4322_0_0j7
  · exact n4322_0_0j8
  · exact n4322_0_0j9
  · exact n4322_0_0j10
private theorem n4323_0_0j0 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t0
private theorem n4323_0_0j1 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t1
private theorem n4323_0_0j2 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t2
private theorem n4323_0_0j3 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t3
private theorem n4323_0_0j5 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t5
private theorem n4323_0_0j6 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4323_0_0v (fun _ => activeSpan127) n4323_0_0t6
private theorem n4323_0_0j7 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t7
private theorem n4323_0_0j8 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t8
private theorem n4323_0_0j9 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4323_0_0v (by simp) n4323_0_0t9
private theorem n4323_0_0j4 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4323_valid endpointValue4324_valid endpointPass4323_4
private theorem n4323_0_0j10 : SpanFeatureComponent (atomOwner ⟨4323,by decide⟩) 127 (⟨42639349,67108864,by decide,by decide⟩ : ℚ) (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4323_valid endpointValue4324_valid endpointPass4323_10
theorem atomReplay4323 : Numerics.SpanFeatureBounds (atomOwner ⟨4323,by decide⟩) (atomSpan ⟨4323,by decide⟩) (atomLeft ⟨4323,by decide⟩) (atomRight ⟨4323,by decide⟩) := by
  have hs : atomSpan ⟨4323,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4323,by decide⟩ = (⟨42639349,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4323,by decide⟩ = (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4323_0_0j0
  · exact n4323_0_0j1
  · exact n4323_0_0j2
  · exact n4323_0_0j3
  · exact n4323_0_0j4
  · exact n4323_0_0j5
  · exact n4323_0_0j6
  · exact n4323_0_0j7
  · exact n4323_0_0j8
  · exact n4323_0_0j9
  · exact n4323_0_0j10
private theorem n4324_0_0j0 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t0
private theorem n4324_0_0j1 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t1
private theorem n4324_0_0j2 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t2
private theorem n4324_0_0j3 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t3
private theorem n4324_0_0j5 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t5
private theorem n4324_0_0j6 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4324_0_0v (fun _ => activeSpan127) n4324_0_0t6
private theorem n4324_0_0j7 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t7
private theorem n4324_0_0j8 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t8
private theorem n4324_0_0j9 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4324_0_0v (by simp) n4324_0_0t9
private theorem n4324_0_0j4 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4324_valid endpointValue4325_valid endpointPass4324_4
private theorem n4324_0_0j10 : SpanFeatureComponent (atomOwner ⟨4324,by decide⟩) 127 (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4324_valid endpointValue4325_valid endpointPass4324_10
theorem atomReplay4324 : Numerics.SpanFeatureBounds (atomOwner ⟨4324,by decide⟩) (atomSpan ⟨4324,by decide⟩) (atomLeft ⟨4324,by decide⟩) (atomRight ⟨4324,by decide⟩) := by
  have hs : atomSpan ⟨4324,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4324,by decide⟩ = (⟨3597726079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4324,by decide⟩ = (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4324_0_0j0
  · exact n4324_0_0j1
  · exact n4324_0_0j2
  · exact n4324_0_0j3
  · exact n4324_0_0j4
  · exact n4324_0_0j5
  · exact n4324_0_0j6
  · exact n4324_0_0j7
  · exact n4324_0_0j8
  · exact n4324_0_0j9
  · exact n4324_0_0j10
private theorem n4325_0_0j0 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t0
private theorem n4325_0_0j1 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t1
private theorem n4325_0_0j2 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t2
private theorem n4325_0_0j3 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t3
private theorem n4325_0_0j5 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t5
private theorem n4325_0_0j6 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4325_0_0v (fun _ => activeSpan127) n4325_0_0t6
private theorem n4325_0_0j7 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t7
private theorem n4325_0_0j8 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t8
private theorem n4325_0_0j9 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4325_0_0v (by simp) n4325_0_0t9
private theorem n4325_0_0j4 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4325_valid endpointValue4326_valid endpointPass4325_4
private theorem n4325_0_0j10 : SpanFeatureComponent (atomOwner ⟨4325,by decide⟩) 127 (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) (⟨16656429,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4325_valid endpointValue4326_valid endpointPass4325_10
theorem atomReplay4325 : Numerics.SpanFeatureBounds (atomOwner ⟨4325,by decide⟩) (atomSpan ⟨4325,by decide⟩) (atomLeft ⟨4325,by decide⟩) (atomRight ⟨4325,by decide⟩) := by
  have hs : atomSpan ⟨4325,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4325,by decide⟩ = (⟨28782058213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4325,by decide⟩ = (⟨16656429,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4325_0_0j0
  · exact n4325_0_0j1
  · exact n4325_0_0j2
  · exact n4325_0_0j3
  · exact n4325_0_0j4
  · exact n4325_0_0j5
  · exact n4325_0_0j6
  · exact n4325_0_0j7
  · exact n4325_0_0j8
  · exact n4325_0_0j9
  · exact n4325_0_0j10
private theorem n4326_0_0j0 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t0
private theorem n4326_0_0j1 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t1
private theorem n4326_0_0j2 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t2
private theorem n4326_0_0j3 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t3
private theorem n4326_0_0j5 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t5
private theorem n4326_0_0j6 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4326_0_0v (fun _ => activeSpan127) n4326_0_0t6
private theorem n4326_0_0j7 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t7
private theorem n4326_0_0j8 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t8
private theorem n4326_0_0j9 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4326_0_0v (by simp) n4326_0_0t9
private theorem n4326_0_0j4 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4326_valid endpointValue4327_valid endpointPass4326_4
private theorem n4326_0_0j10 : SpanFeatureComponent (atomOwner ⟨4326,by decide⟩) 127 (⟨16656429,26214400,by decide,by decide⟩ : ℚ) (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4326_valid endpointValue4327_valid endpointPass4326_10
theorem atomReplay4326 : Numerics.SpanFeatureBounds (atomOwner ⟨4326,by decide⟩) (atomSpan ⟨4326,by decide⟩) (atomLeft ⟨4326,by decide⟩) (atomRight ⟨4326,by decide⟩) := by
  have hs : atomSpan ⟨4326,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4326,by decide⟩ = (⟨16656429,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4326,by decide⟩ = (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4326_0_0j0
  · exact n4326_0_0j1
  · exact n4326_0_0j2
  · exact n4326_0_0j3
  · exact n4326_0_0j4
  · exact n4326_0_0j5
  · exact n4326_0_0j6
  · exact n4326_0_0j7
  · exact n4326_0_0j8
  · exact n4326_0_0j9
  · exact n4326_0_0j10
private theorem n4327_0_0j0 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t0
private theorem n4327_0_0j1 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t1
private theorem n4327_0_0j2 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t2
private theorem n4327_0_0j3 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t3
private theorem n4327_0_0j5 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t5
private theorem n4327_0_0j6 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4327_0_0v (fun _ => activeSpan127) n4327_0_0t6
private theorem n4327_0_0j7 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t7
private theorem n4327_0_0j8 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t8
private theorem n4327_0_0j9 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4327_0_0v (by simp) n4327_0_0t9
private theorem n4327_0_0j4 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4327_valid endpointValue4328_valid endpointPass4327_4
private theorem n4327_0_0j10 : SpanFeatureComponent (atomOwner ⟨4327,by decide⟩) 127 (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4327_valid endpointValue4328_valid endpointPass4327_10
theorem atomReplay4327 : Numerics.SpanFeatureBounds (atomOwner ⟨4327,by decide⟩) (atomSpan ⟨4327,by decide⟩) (atomLeft ⟨4327,by decide⟩) (atomRight ⟨4327,by decide⟩) := by
  have hs : atomSpan ⟨4327,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4327,by decide⟩ = (⟨28782561923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4327,by decide⟩ = (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4327_0_0j0
  · exact n4327_0_0j1
  · exact n4327_0_0j2
  · exact n4327_0_0j3
  · exact n4327_0_0j4
  · exact n4327_0_0j5
  · exact n4327_0_0j6
  · exact n4327_0_0j7
  · exact n4327_0_0j8
  · exact n4327_0_0j9
  · exact n4327_0_0j10
private theorem n4328_0_0j0 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t0
private theorem n4328_0_0j1 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t1
private theorem n4328_0_0j2 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t2
private theorem n4328_0_0j3 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t3
private theorem n4328_0_0j5 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t5
private theorem n4328_0_0j6 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4328_0_0v (fun _ => activeSpan127) n4328_0_0t6
private theorem n4328_0_0j7 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t7
private theorem n4328_0_0j8 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t8
private theorem n4328_0_0j9 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4328_0_0v (by simp) n4328_0_0t9
private theorem n4328_0_0j4 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4328_valid endpointValue4329_valid endpointPass4328_4
private theorem n4328_0_0j10 : SpanFeatureComponent (atomOwner ⟨4328,by decide⟩) 127 (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4328_valid endpointValue4329_valid endpointPass4328_10
theorem atomReplay4328 : Numerics.SpanFeatureBounds (atomOwner ⟨4328,by decide⟩) (atomSpan ⟨4328,by decide⟩) (atomLeft ⟨4328,by decide⟩) (atomRight ⟨4328,by decide⟩) := by
  have hs : atomSpan ⟨4328,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4328,by decide⟩ = (⟨719570401,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4328,by decide⟩ = (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4328_0_0j0
  · exact n4328_0_0j1
  · exact n4328_0_0j2
  · exact n4328_0_0j3
  · exact n4328_0_0j4
  · exact n4328_0_0j5
  · exact n4328_0_0j6
  · exact n4328_0_0j7
  · exact n4328_0_0j8
  · exact n4328_0_0j9
  · exact n4328_0_0j10
private theorem n4329_0_0j0 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t0
private theorem n4329_0_0j1 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t1
private theorem n4329_0_0j2 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t2
private theorem n4329_0_0j3 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t3
private theorem n4329_0_0j5 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t5
private theorem n4329_0_0j6 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4329_0_0v (fun _ => activeSpan127) n4329_0_0t6
private theorem n4329_0_0j7 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t7
private theorem n4329_0_0j8 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t8
private theorem n4329_0_0j9 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4329_0_0v (by simp) n4329_0_0t9
private theorem n4329_0_0j4 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4329_valid endpointValue4330_valid endpointPass4329_4
private theorem n4329_0_0j10 : SpanFeatureComponent (atomOwner ⟨4329,by decide⟩) 127 (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) (⟨56217439,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4329_valid endpointValue4330_valid endpointPass4329_10
theorem atomReplay4329 : Numerics.SpanFeatureBounds (atomOwner ⟨4329,by decide⟩) (atomSpan ⟨4329,by decide⟩) (atomLeft ⟨4329,by decide⟩) (atomRight ⟨4329,by decide⟩) := by
  have hs : atomSpan ⟨4329,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4329,by decide⟩ = (⟨1066039691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4329,by decide⟩ = (⟨56217439,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4329_0_0j0
  · exact n4329_0_0j1
  · exact n4329_0_0j2
  · exact n4329_0_0j3
  · exact n4329_0_0j4
  · exact n4329_0_0j5
  · exact n4329_0_0j6
  · exact n4329_0_0j7
  · exact n4329_0_0j8
  · exact n4329_0_0j9
  · exact n4329_0_0j10
private theorem n4330_0_0j0 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t0
private theorem n4330_0_0j1 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t1
private theorem n4330_0_0j2 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t2
private theorem n4330_0_0j3 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t3
private theorem n4330_0_0j5 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t5
private theorem n4330_0_0j6 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4330_0_0v (fun _ => activeSpan127) n4330_0_0t6
private theorem n4330_0_0j7 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t7
private theorem n4330_0_0j8 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t8
private theorem n4330_0_0j9 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4330_0_0v (by simp) n4330_0_0t9
private theorem n4330_0_0j4 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4330_valid endpointValue4331_valid endpointPass4330_4
private theorem n4330_0_0j10 : SpanFeatureComponent (atomOwner ⟨4330,by decide⟩) 127 (⟨56217439,88473600,by decide,by decide⟩ : ℚ) (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4330_valid endpointValue4331_valid endpointPass4330_10
theorem atomReplay4330 : Numerics.SpanFeatureBounds (atomOwner ⟨4330,by decide⟩) (atomSpan ⟨4330,by decide⟩) (atomLeft ⟨4330,by decide⟩) (atomRight ⟨4330,by decide⟩) := by
  have hs : atomSpan ⟨4330,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4330,by decide⟩ = (⟨56217439,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4330,by decide⟩ = (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4330_0_0j0
  · exact n4330_0_0j1
  · exact n4330_0_0j2
  · exact n4330_0_0j3
  · exact n4330_0_0j4
  · exact n4330_0_0j5
  · exact n4330_0_0j6
  · exact n4330_0_0j7
  · exact n4330_0_0j8
  · exact n4330_0_0j9
  · exact n4330_0_0j10
private theorem n4331_0_0j0 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t0
private theorem n4331_0_0j1 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t1
private theorem n4331_0_0j2 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t2
private theorem n4331_0_0j3 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t3
private theorem n4331_0_0j5 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t5
private theorem n4331_0_0j6 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4331_0_0v (fun _ => activeSpan127) n4331_0_0t6
private theorem n4331_0_0j7 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t7
private theorem n4331_0_0j8 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t8
private theorem n4331_0_0j9 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4331_0_0v (by simp) n4331_0_0t9
private theorem n4331_0_0j4 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4331_valid endpointValue4332_valid endpointPass4331_4
private theorem n4331_0_0j10 : SpanFeatureComponent (atomOwner ⟨4331,by decide⟩) 127 (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) (⟨133258553,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4331_valid endpointValue4332_valid endpointPass4331_10
theorem atomReplay4331 : Numerics.SpanFeatureBounds (atomOwner ⟨4331,by decide⟩) (atomSpan ⟨4331,by decide⟩) (atomLeft ⟨4331,by decide⟩) (atomRight ⟨4331,by decide⟩) := by
  have hs : atomSpan ⟨4331,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4331,by decide⟩ = (⟨28783587367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4331,by decide⟩ = (⟨133258553,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4331_0_0j0
  · exact n4331_0_0j1
  · exact n4331_0_0j2
  · exact n4331_0_0j3
  · exact n4331_0_0j4
  · exact n4331_0_0j5
  · exact n4331_0_0j6
  · exact n4331_0_0j7
  · exact n4331_0_0j8
  · exact n4331_0_0j9
  · exact n4331_0_0j10
private theorem n4332_0_0j0 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t0
private theorem n4332_0_0j1 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t1
private theorem n4332_0_0j2 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t2
private theorem n4332_0_0j3 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t3
private theorem n4332_0_0j5 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t5
private theorem n4332_0_0j6 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4332_0_0v (fun _ => activeSpan127) n4332_0_0t6
private theorem n4332_0_0j7 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t7
private theorem n4332_0_0j8 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t8
private theorem n4332_0_0j9 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4332_0_0v (by simp) n4332_0_0t9
private theorem n4332_0_0j4 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4332_valid endpointValue4333_valid endpointPass4332_4
private theorem n4332_0_0j10 : SpanFeatureComponent (atomOwner ⟨4332,by decide⟩) 127 (⟨133258553,209715200,by decide,by decide⟩ : ℚ) (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4332_valid endpointValue4333_valid endpointPass4332_10
theorem atomReplay4332 : Numerics.SpanFeatureBounds (atomOwner ⟨4332,by decide⟩) (atomSpan ⟨4332,by decide⟩) (atomLeft ⟨4332,by decide⟩) (atomRight ⟨4332,by decide⟩) := by
  have hs : atomSpan ⟨4332,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4332,by decide⟩ = (⟨133258553,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4332,by decide⟩ = (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4332_0_0j0
  · exact n4332_0_0j1
  · exact n4332_0_0j2
  · exact n4332_0_0j3
  · exact n4332_0_0j4
  · exact n4332_0_0j5
  · exact n4332_0_0j6
  · exact n4332_0_0j7
  · exact n4332_0_0j8
  · exact n4332_0_0j9
  · exact n4332_0_0j10
private theorem n4333_0_0j0 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t0
private theorem n4333_0_0j1 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t1
private theorem n4333_0_0j2 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t2
private theorem n4333_0_0j3 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t3
private theorem n4333_0_0j5 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t5
private theorem n4333_0_0j6 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4333_0_0v (fun _ => activeSpan127) n4333_0_0t6
private theorem n4333_0_0j7 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t7
private theorem n4333_0_0j8 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t8
private theorem n4333_0_0j9 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4333_0_0v (by simp) n4333_0_0t9
private theorem n4333_0_0j4 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4333_valid endpointValue4334_valid endpointPass4333_4
private theorem n4333_0_0j10 : SpanFeatureComponent (atomOwner ⟨4333,by decide⟩) 127 (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) (⟨449755813,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4333_valid endpointValue4334_valid endpointPass4333_10
theorem atomReplay4333 : Numerics.SpanFeatureBounds (atomOwner ⟨4333,by decide⟩) (atomSpan ⟨4333,by decide⟩) (atomLeft ⟨4333,by decide⟩) (atomRight ⟨4333,by decide⟩) := by
  have hs : atomSpan ⟨4333,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4333,by decide⟩ = (⟨5756821801,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4333,by decide⟩ = (⟨449755813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4333_0_0j0
  · exact n4333_0_0j1
  · exact n4333_0_0j2
  · exact n4333_0_0j3
  · exact n4333_0_0j4
  · exact n4333_0_0j5
  · exact n4333_0_0j6
  · exact n4333_0_0j7
  · exact n4333_0_0j8
  · exact n4333_0_0j9
  · exact n4333_0_0j10
private theorem n4334_0_0j0 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t0
private theorem n4334_0_0j1 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t1
private theorem n4334_0_0j2 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t2
private theorem n4334_0_0j3 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t3
private theorem n4334_0_0j5 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t5
private theorem n4334_0_0j6 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4334_0_0v (fun _ => activeSpan127) n4334_0_0t6
private theorem n4334_0_0j7 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t7
private theorem n4334_0_0j8 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t8
private theorem n4334_0_0j9 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4334_0_0v (by simp) n4334_0_0t9
private theorem n4334_0_0j4 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4334_valid endpointValue4335_valid endpointPass4334_4
private theorem n4334_0_0j10 : SpanFeatureComponent (atomOwner ⟨4334,by decide⟩) 127 (⟨449755813,707788800,by decide,by decide⟩ : ℚ) (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4334_valid endpointValue4335_valid endpointPass4334_10
theorem atomReplay4334 : Numerics.SpanFeatureBounds (atomOwner ⟨4334,by decide⟩) (atomSpan ⟨4334,by decide⟩) (atomLeft ⟨4334,by decide⟩) (atomRight ⟨4334,by decide⟩) := by
  have hs : atomSpan ⟨4334,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4334,by decide⟩ = (⟨449755813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4334,by decide⟩ = (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4334_0_0j0
  · exact n4334_0_0j1
  · exact n4334_0_0j2
  · exact n4334_0_0j3
  · exact n4334_0_0j4
  · exact n4334_0_0j5
  · exact n4334_0_0j6
  · exact n4334_0_0j7
  · exact n4334_0_0j8
  · exact n4334_0_0j9
  · exact n4334_0_0j10
private theorem n4335_0_0j0 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t0
private theorem n4335_0_0j1 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t1
private theorem n4335_0_0j2 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t2
private theorem n4335_0_0j3 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t3
private theorem n4335_0_0j5 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t5
private theorem n4335_0_0j6 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4335_0_0v (fun _ => activeSpan127) n4335_0_0t6
private theorem n4335_0_0j7 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t7
private theorem n4335_0_0j8 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t8
private theorem n4335_0_0j9 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4335_0_0v (by simp) n4335_0_0t9
private theorem n4335_0_0j4 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4335_valid endpointValue4336_valid endpointPass4335_4
private theorem n4335_0_0j10 : SpanFeatureComponent (atomOwner ⟨4335,by decide⟩) 127 (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4335_valid endpointValue4336_valid endpointPass4335_10
theorem atomReplay4335 : Numerics.SpanFeatureBounds (atomOwner ⟨4335,by decide⟩) (atomSpan ⟨4335,by decide⟩) (atomLeft ⟨4335,by decide⟩) (atomRight ⟨4335,by decide⟩) := by
  have hs : atomSpan ⟨4335,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4335,by decide⟩ = (⟨1066097649,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4335,by decide⟩ = (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4335_0_0j0
  · exact n4335_0_0j1
  · exact n4335_0_0j2
  · exact n4335_0_0j3
  · exact n4335_0_0j4
  · exact n4335_0_0j5
  · exact n4335_0_0j6
  · exact n4335_0_0j7
  · exact n4335_0_0j8
  · exact n4335_0_0j9
  · exact n4335_0_0j10
private theorem n4336_0_0j0 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t0
private theorem n4336_0_0j1 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t1
private theorem n4336_0_0j2 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t2
private theorem n4336_0_0j3 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t3
private theorem n4336_0_0j5 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t5
private theorem n4336_0_0j6 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4336_0_0v (fun _ => activeSpan127) n4336_0_0t6
private theorem n4336_0_0j7 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t7
private theorem n4336_0_0j8 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t8
private theorem n4336_0_0j9 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4336_0_0v (by simp) n4336_0_0t9
private theorem n4336_0_0j4 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4336_valid endpointValue4337_valid endpointPass4336_4
private theorem n4336_0_0j10 : SpanFeatureComponent (atomOwner ⟨4336,by decide⟩) 127 (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4336_valid endpointValue4337_valid endpointPass4336_10
theorem atomReplay4336 : Numerics.SpanFeatureBounds (atomOwner ⟨4336,by decide⟩) (atomSpan ⟨4336,by decide⟩) (atomLeft ⟨4336,by decide⟩) (atomRight ⟨4336,by decide⟩) := by
  have hs : atomSpan ⟨4336,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4336,by decide⟩ = (⟨3598112809,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4336,by decide⟩ = (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4336_0_0j0
  · exact n4336_0_0j1
  · exact n4336_0_0j2
  · exact n4336_0_0j3
  · exact n4336_0_0j4
  · exact n4336_0_0j5
  · exact n4336_0_0j6
  · exact n4336_0_0j7
  · exact n4336_0_0j8
  · exact n4336_0_0j9
  · exact n4336_0_0j10
private theorem n4337_0_0j0 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t0
private theorem n4337_0_0j1 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t1
private theorem n4337_0_0j2 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t2
private theorem n4337_0_0j3 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t3
private theorem n4337_0_0j5 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t5
private theorem n4337_0_0j6 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4337_0_0v (fun _ => activeSpan127) n4337_0_0t6
private theorem n4337_0_0j7 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t7
private theorem n4337_0_0j8 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t8
private theorem n4337_0_0j9 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4337_0_0v (by simp) n4337_0_0t9
private theorem n4337_0_0j4 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4337_valid endpointValue4338_valid endpointPass4337_4
private theorem n4337_0_0j10 : SpanFeatureComponent (atomOwner ⟨4337,by decide⟩) 127 (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) (⟨52057,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4337_valid endpointValue4338_valid endpointPass4337_10
theorem atomReplay4337 : Numerics.SpanFeatureBounds (atomOwner ⟨4337,by decide⟩) (atomSpan ⟨4337,by decide⟩) (atomLeft ⟨4337,by decide⟩) (atomRight ⟨4337,by decide⟩) := by
  have hs : atomSpan ⟨4337,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4337,by decide⟩ = (⟨28785169873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4337,by decide⟩ = (⟨52057,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4337_0_0j0
  · exact n4337_0_0j1
  · exact n4337_0_0j2
  · exact n4337_0_0j3
  · exact n4337_0_0j4
  · exact n4337_0_0j5
  · exact n4337_0_0j6
  · exact n4337_0_0j7
  · exact n4337_0_0j8
  · exact n4337_0_0j9
  · exact n4337_0_0j10
private theorem n4338_0_0j0 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t0
private theorem n4338_0_0j1 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t1
private theorem n4338_0_0j2 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t2
private theorem n4338_0_0j3 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t3
private theorem n4338_0_0j5 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t5
private theorem n4338_0_0j6 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4338_0_0v (fun _ => activeSpan127) n4338_0_0t6
private theorem n4338_0_0j7 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t7
private theorem n4338_0_0j8 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t8
private theorem n4338_0_0j9 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4338_0_0v (by simp) n4338_0_0t9
private theorem n4338_0_0j4 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4338_valid endpointValue4339_valid endpointPass4338_4
private theorem n4338_0_0j10 : SpanFeatureComponent (atomOwner ⟨4338,by decide⟩) 127 (⟨52057,81920,by decide,by decide⟩ : ℚ) (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4338_valid endpointValue4339_valid endpointPass4338_10
theorem atomReplay4338 : Numerics.SpanFeatureBounds (atomOwner ⟨4338,by decide⟩) (atomSpan ⟨4338,by decide⟩) (atomLeft ⟨4338,by decide⟩) (atomRight ⟨4338,by decide⟩) := by
  have hs : atomSpan ⟨4338,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4338,by decide⟩ = (⟨52057,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4338,by decide⟩ = (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4338_0_0j0
  · exact n4338_0_0j1
  · exact n4338_0_0j2
  · exact n4338_0_0j3
  · exact n4338_0_0j4
  · exact n4338_0_0j5
  · exact n4338_0_0j6
  · exact n4338_0_0j7
  · exact n4338_0_0j8
  · exact n4338_0_0j9
  · exact n4338_0_0j10
private theorem n4339_0_0j0 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t0
private theorem n4339_0_0j1 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t1
private theorem n4339_0_0j2 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t2
private theorem n4339_0_0j3 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t3
private theorem n4339_0_0j5 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t5
private theorem n4339_0_0j6 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4339_0_0v (fun _ => activeSpan127) n4339_0_0t6
private theorem n4339_0_0j7 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t7
private theorem n4339_0_0j8 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t8
private theorem n4339_0_0j9 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4339_0_0v (by simp) n4339_0_0t9
private theorem n4339_0_0j4 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4339_valid endpointValue4340_valid endpointPass4339_4
private theorem n4339_0_0j10 : SpanFeatureComponent (atomOwner ⟨4339,by decide⟩) 127 (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4339_valid endpointValue4340_valid endpointPass4339_10
theorem atomReplay4339 : Numerics.SpanFeatureBounds (atomOwner ⟨4339,by decide⟩) (atomSpan ⟨4339,by decide⟩) (atomLeft ⟨4339,by decide⟩) (atomRight ⟨4339,by decide⟩) := by
  have hs : atomSpan ⟨4339,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4339,by decide⟩ = (⟨28785709007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4339,by decide⟩ = (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4339_0_0j0
  · exact n4339_0_0j1
  · exact n4339_0_0j2
  · exact n4339_0_0j3
  · exact n4339_0_0j4
  · exact n4339_0_0j5
  · exact n4339_0_0j6
  · exact n4339_0_0j7
  · exact n4339_0_0j8
  · exact n4339_0_0j9
  · exact n4339_0_0j10
private theorem n4340_0_0j0 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t0
private theorem n4340_0_0j1 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t1
private theorem n4340_0_0j2 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t2
private theorem n4340_0_0j3 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t3
private theorem n4340_0_0j5 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t5
private theorem n4340_0_0j6 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4340_0_0v (fun _ => activeSpan127) n4340_0_0t6
private theorem n4340_0_0j7 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t7
private theorem n4340_0_0j8 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t8
private theorem n4340_0_0j9 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4340_0_0v (by simp) n4340_0_0t9
private theorem n4340_0_0j4 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4340_valid endpointValue4341_valid endpointPass4340_4
private theorem n4340_0_0j10 : SpanFeatureComponent (atomOwner ⟨4340,by decide⟩) 127 (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4340_valid endpointValue4341_valid endpointPass4340_10
theorem atomReplay4340 : Numerics.SpanFeatureBounds (atomOwner ⟨4340,by decide⟩) (atomSpan ⟨4340,by decide⟩) (atomLeft ⟨4340,by decide⟩) (atomRight ⟨4340,by decide⟩) := by
  have hs : atomSpan ⟨4340,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4340,by decide⟩ = (⟨3598247591,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4340,by decide⟩ = (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4340_0_0j0
  · exact n4340_0_0j1
  · exact n4340_0_0j2
  · exact n4340_0_0j3
  · exact n4340_0_0j4
  · exact n4340_0_0j5
  · exact n4340_0_0j6
  · exact n4340_0_0j7
  · exact n4340_0_0j8
  · exact n4340_0_0j9
  · exact n4340_0_0j10
private theorem n4341_0_0j0 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t0
private theorem n4341_0_0j1 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t1
private theorem n4341_0_0j2 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t2
private theorem n4341_0_0j3 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t3
private theorem n4341_0_0j5 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t5
private theorem n4341_0_0j6 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4341_0_0v (fun _ => activeSpan127) n4341_0_0t6
private theorem n4341_0_0j7 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t7
private theorem n4341_0_0j8 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t8
private theorem n4341_0_0j9 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4341_0_0v (by simp) n4341_0_0t9
private theorem n4341_0_0j4 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4341_valid endpointValue4342_valid endpointPass4341_4
private theorem n4341_0_0j10 : SpanFeatureComponent (atomOwner ⟨4341,by decide⟩) 127 (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) (⟨449789507,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4341_valid endpointValue4342_valid endpointPass4341_10
theorem atomReplay4341 : Numerics.SpanFeatureBounds (atomOwner ⟨4341,by decide⟩) (atomSpan ⟨4341,by decide⟩) (atomLeft ⟨4341,by decide⟩) (atomRight ⟨4341,by decide⟩) := by
  have hs : atomSpan ⟨4341,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4341,by decide⟩ = (⟨1066157551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4341,by decide⟩ = (⟨449789507,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4341_0_0j0
  · exact n4341_0_0j1
  · exact n4341_0_0j2
  · exact n4341_0_0j3
  · exact n4341_0_0j4
  · exact n4341_0_0j5
  · exact n4341_0_0j6
  · exact n4341_0_0j7
  · exact n4341_0_0j8
  · exact n4341_0_0j9
  · exact n4341_0_0j10
private theorem n4342_0_0j0 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t0
private theorem n4342_0_0j1 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t1
private theorem n4342_0_0j2 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t2
private theorem n4342_0_0j3 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t3
private theorem n4342_0_0j5 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t5
private theorem n4342_0_0j6 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4342_0_0v (fun _ => activeSpan127) n4342_0_0t6
private theorem n4342_0_0j7 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t7
private theorem n4342_0_0j8 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t8
private theorem n4342_0_0j9 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4342_0_0v (by simp) n4342_0_0t9
private theorem n4342_0_0j4 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4342_valid endpointValue4343_valid endpointPass4342_4
private theorem n4342_0_0j10 : SpanFeatureComponent (atomOwner ⟨4342,by decide⟩) 127 (⟨449789507,707788800,by decide,by decide⟩ : ℚ) (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4342_valid endpointValue4343_valid endpointPass4342_10
theorem atomReplay4342 : Numerics.SpanFeatureBounds (atomOwner ⟨4342,by decide⟩) (atomSpan ⟨4342,by decide⟩) (atomLeft ⟨4342,by decide⟩) (atomRight ⟨4342,by decide⟩) := by
  have hs : atomSpan ⟨4342,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4342,by decide⟩ = (⟨449789507,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4342,by decide⟩ = (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4342_0_0j0
  · exact n4342_0_0j1
  · exact n4342_0_0j2
  · exact n4342_0_0j3
  · exact n4342_0_0j4
  · exact n4342_0_0j5
  · exact n4342_0_0j6
  · exact n4342_0_0j7
  · exact n4342_0_0j8
  · exact n4342_0_0j9
  · exact n4342_0_0j10
private theorem n4343_0_0j0 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t0
private theorem n4343_0_0j1 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t1
private theorem n4343_0_0j2 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t2
private theorem n4343_0_0j3 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t3
private theorem n4343_0_0j5 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t5
private theorem n4343_0_0j6 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4343_0_0v (fun _ => activeSpan127) n4343_0_0t6
private theorem n4343_0_0j7 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t7
private theorem n4343_0_0j8 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t8
private theorem n4343_0_0j9 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4343_0_0v (by simp) n4343_0_0t9
private theorem n4343_0_0j4 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4343_valid endpointValue4344_valid endpointPass4343_4
private theorem n4343_0_0j10 : SpanFeatureComponent (atomOwner ⟨4343,by decide⟩) 127 (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) (⟨133273527,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4343_valid endpointValue4344_valid endpointPass4343_10
theorem atomReplay4343 : Numerics.SpanFeatureBounds (atomOwner ⟨4343,by decide⟩) (atomSpan ⟨4343,by decide⟩) (atomLeft ⟨4343,by decide⟩) (atomRight ⟨4343,by decide⟩) := by
  have hs : atomSpan ⟨4343,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4343,by decide⟩ = (⟨5757360887,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4343,by decide⟩ = (⟨133273527,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4343_0_0j0
  · exact n4343_0_0j1
  · exact n4343_0_0j2
  · exact n4343_0_0j3
  · exact n4343_0_0j4
  · exact n4343_0_0j5
  · exact n4343_0_0j6
  · exact n4343_0_0j7
  · exact n4343_0_0j8
  · exact n4343_0_0j9
  · exact n4343_0_0j10
private theorem n4344_0_0j0 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t0
private theorem n4344_0_0j1 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t1
private theorem n4344_0_0j2 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t2
private theorem n4344_0_0j3 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t3
private theorem n4344_0_0j5 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t5
private theorem n4344_0_0j6 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4344_0_0v (fun _ => activeSpan127) n4344_0_0t6
private theorem n4344_0_0j7 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t7
private theorem n4344_0_0j8 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t8
private theorem n4344_0_0j9 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4344_0_0v (by simp) n4344_0_0t9
private theorem n4344_0_0j4 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4344_valid endpointValue4345_valid endpointPass4344_4
private theorem n4344_0_0j10 : SpanFeatureComponent (atomOwner ⟨4344,by decide⟩) 127 (⟨133273527,209715200,by decide,by decide⟩ : ℚ) (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4344_valid endpointValue4345_valid endpointPass4344_10
theorem atomReplay4344 : Numerics.SpanFeatureBounds (atomOwner ⟨4344,by decide⟩) (atomSpan ⟨4344,by decide⟩) (atomLeft ⟨4344,by decide⟩) (atomRight ⟨4344,by decide⟩) := by
  have hs : atomSpan ⟨4344,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4344,by decide⟩ = (⟨133273527,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4344,by decide⟩ = (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4344_0_0j0
  · exact n4344_0_0j1
  · exact n4344_0_0j2
  · exact n4344_0_0j3
  · exact n4344_0_0j4
  · exact n4344_0_0j5
  · exact n4344_0_0j6
  · exact n4344_0_0j7
  · exact n4344_0_0j8
  · exact n4344_0_0j9
  · exact n4344_0_0j10
private theorem n4345_0_0j0 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t0
private theorem n4345_0_0j1 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t1
private theorem n4345_0_0j2 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t2
private theorem n4345_0_0j3 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t3
private theorem n4345_0_0j5 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t5
private theorem n4345_0_0j6 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4345_0_0v (fun _ => activeSpan127) n4345_0_0t6
private theorem n4345_0_0j7 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t7
private theorem n4345_0_0j8 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t8
private theorem n4345_0_0j9 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4345_0_0v (by simp) n4345_0_0t9
private theorem n4345_0_0j4 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4345_valid endpointValue4346_valid endpointPass4345_4
private theorem n4345_0_0j10 : SpanFeatureComponent (atomOwner ⟨4345,by decide⟩) 127 (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) (⟨56225861,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4345_valid endpointValue4346_valid endpointPass4345_10
theorem atomReplay4345 : Numerics.SpanFeatureBounds (atomOwner ⟨4345,by decide⟩) (atomSpan ⟨4345,by decide⟩) (atomLeft ⟨4345,by decide⟩) (atomRight ⟨4345,by decide⟩) := by
  have hs : atomSpan ⟨4345,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4345,by decide⟩ = (⟨28787360633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4345,by decide⟩ = (⟨56225861,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4345_0_0j0
  · exact n4345_0_0j1
  · exact n4345_0_0j2
  · exact n4345_0_0j3
  · exact n4345_0_0j4
  · exact n4345_0_0j5
  · exact n4345_0_0j6
  · exact n4345_0_0j7
  · exact n4345_0_0j8
  · exact n4345_0_0j9
  · exact n4345_0_0j10
private theorem n4346_0_0j0 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t0
private theorem n4346_0_0j1 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t1
private theorem n4346_0_0j2 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t2
private theorem n4346_0_0j3 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t3
private theorem n4346_0_0j5 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t5
private theorem n4346_0_0j6 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4346_0_0v (fun _ => activeSpan127) n4346_0_0t6
private theorem n4346_0_0j7 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t7
private theorem n4346_0_0j8 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t8
private theorem n4346_0_0j9 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4346_0_0v (by simp) n4346_0_0t9
private theorem n4346_0_0j4 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4346_valid endpointValue4347_valid endpointPass4346_4
private theorem n4346_0_0j10 : SpanFeatureComponent (atomOwner ⟨4346,by decide⟩) 127 (⟨56225861,88473600,by decide,by decide⟩ : ℚ) (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4346_valid endpointValue4347_valid endpointPass4346_10
theorem atomReplay4346 : Numerics.SpanFeatureBounds (atomOwner ⟨4346,by decide⟩) (atomSpan ⟨4346,by decide⟩) (atomLeft ⟨4346,by decide⟩) (atomRight ⟨4346,by decide⟩) := by
  have hs : atomSpan ⟨4346,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4346,by decide⟩ = (⟨56225861,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4346,by decide⟩ = (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4346_0_0j0
  · exact n4346_0_0j1
  · exact n4346_0_0j2
  · exact n4346_0_0j3
  · exact n4346_0_0j4
  · exact n4346_0_0j5
  · exact n4346_0_0j6
  · exact n4346_0_0j7
  · exact n4346_0_0j8
  · exact n4346_0_0j9
  · exact n4346_0_0j10
private theorem n4347_0_0j0 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t0
private theorem n4347_0_0j1 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t1
private theorem n4347_0_0j2 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t2
private theorem n4347_0_0j3 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t3
private theorem n4347_0_0j5 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t5
private theorem n4347_0_0j6 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4347_0_0v (fun _ => activeSpan127) n4347_0_0t6
private theorem n4347_0_0j7 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t7
private theorem n4347_0_0j8 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t8
private theorem n4347_0_0j9 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4347_0_0v (by simp) n4347_0_0t9
private theorem n4347_0_0j4 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4347_valid endpointValue4348_valid endpointPass4347_4
private theorem n4347_0_0j10 : SpanFeatureComponent (atomOwner ⟨4347,by decide⟩) 127 (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) (⟨143941027,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4347_valid endpointValue4348_valid endpointPass4347_10
theorem atomReplay4347 : Numerics.SpanFeatureBounds (atomOwner ⟨4347,by decide⟩) (atomSpan ⟨4347,by decide⟩) (atomLeft ⟨4347,by decide⟩) (atomRight ⟨4347,by decide⟩) := by
  have hs : atomSpan ⟨4347,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4347,by decide⟩ = (⟨1066219349,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4347,by decide⟩ = (⟨143941027,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4347_0_0j0
  · exact n4347_0_0j1
  · exact n4347_0_0j2
  · exact n4347_0_0j3
  · exact n4347_0_0j4
  · exact n4347_0_0j5
  · exact n4347_0_0j6
  · exact n4347_0_0j7
  · exact n4347_0_0j8
  · exact n4347_0_0j9
  · exact n4347_0_0j10
private theorem n4348_0_0j0 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t0
private theorem n4348_0_0j1 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t1
private theorem n4348_0_0j2 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t2
private theorem n4348_0_0j3 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t3
private theorem n4348_0_0j5 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t5
private theorem n4348_0_0j6 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4348_0_0v (fun _ => activeSpan127) n4348_0_0t6
private theorem n4348_0_0j7 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t7
private theorem n4348_0_0j8 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t8
private theorem n4348_0_0j9 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4348_0_0v (by simp) n4348_0_0t9
private theorem n4348_0_0j4 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4348_valid endpointValue4349_valid endpointPass4348_4
private theorem n4348_0_0j10 : SpanFeatureComponent (atomOwner ⟨4348,by decide⟩) 127 (⟨143941027,226492416,by decide,by decide⟩ : ℚ) (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4348_valid endpointValue4349_valid endpointPass4348_10
theorem atomReplay4348 : Numerics.SpanFeatureBounds (atomOwner ⟨4348,by decide⟩) (atomSpan ⟨4348,by decide⟩) (atomLeft ⟨4348,by decide⟩) (atomRight ⟨4348,by decide⟩) := by
  have hs : atomSpan ⟨4348,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4348,by decide⟩ = (⟨143941027,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4348,by decide⟩ = (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4348_0_0j0
  · exact n4348_0_0j1
  · exact n4348_0_0j2
  · exact n4348_0_0j3
  · exact n4348_0_0j4
  · exact n4348_0_0j5
  · exact n4348_0_0j6
  · exact n4348_0_0j7
  · exact n4348_0_0j8
  · exact n4348_0_0j9
  · exact n4348_0_0j10
private theorem n4349_0_0j0 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t0
private theorem n4349_0_0j1 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t1
private theorem n4349_0_0j2 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t2
private theorem n4349_0_0j3 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t3
private theorem n4349_0_0j5 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t5
private theorem n4349_0_0j6 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4349_0_0v (fun _ => activeSpan127) n4349_0_0t6
private theorem n4349_0_0j7 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t7
private theorem n4349_0_0j8 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t8
private theorem n4349_0_0j9 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4349_0_0v (by simp) n4349_0_0t9
private theorem n4349_0_0j4 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4349_valid endpointValue4350_valid endpointPass4349_4
private theorem n4349_0_0j10 : SpanFeatureComponent (atomOwner ⟨4349,by decide⟩) 127 (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) (⟨16660171,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4349_valid endpointValue4350_valid endpointPass4349_10
theorem atomReplay4349 : Numerics.SpanFeatureBounds (atomOwner ⟨4349,by decide⟩) (atomSpan ⟨4349,by decide⟩) (atomLeft ⟨4349,by decide⟩) (atomRight ⟨4349,by decide⟩) := by
  have hs : atomSpan ⟨4349,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4349,by decide⟩ = (⟨28788489757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4349,by decide⟩ = (⟨16660171,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4349_0_0j0
  · exact n4349_0_0j1
  · exact n4349_0_0j2
  · exact n4349_0_0j3
  · exact n4349_0_0j4
  · exact n4349_0_0j5
  · exact n4349_0_0j6
  · exact n4349_0_0j7
  · exact n4349_0_0j8
  · exact n4349_0_0j9
  · exact n4349_0_0j10
private theorem n4350_0_0j0 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t0
private theorem n4350_0_0j1 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t1
private theorem n4350_0_0j2 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t2
private theorem n4350_0_0j3 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t3
private theorem n4350_0_0j5 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t5
private theorem n4350_0_0j6 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4350_0_0v (fun _ => activeSpan127) n4350_0_0t6
private theorem n4350_0_0j7 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t7
private theorem n4350_0_0j8 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t8
private theorem n4350_0_0j9 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4350_0_0v (by simp) n4350_0_0t9
private theorem n4350_0_0j4 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4350_valid endpointValue4351_valid endpointPass4350_4
private theorem n4350_0_0j10 : SpanFeatureComponent (atomOwner ⟨4350,by decide⟩) 127 (⟨16660171,26214400,by decide,by decide⟩ : ℚ) (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4350_valid endpointValue4351_valid endpointPass4350_10
theorem atomReplay4350 : Numerics.SpanFeatureBounds (atomOwner ⟨4350,by decide⟩) (atomSpan ⟨4350,by decide⟩) (atomLeft ⟨4350,by decide⟩) (atomRight ⟨4350,by decide⟩) := by
  have hs : atomSpan ⟨4350,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4350,by decide⟩ = (⟨16660171,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4350,by decide⟩ = (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4350_0_0j0
  · exact n4350_0_0j1
  · exact n4350_0_0j2
  · exact n4350_0_0j3
  · exact n4350_0_0j4
  · exact n4350_0_0j5
  · exact n4350_0_0j6
  · exact n4350_0_0j7
  · exact n4350_0_0j8
  · exact n4350_0_0j9
  · exact n4350_0_0j10
private theorem n4351_0_0j0 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t0
private theorem n4351_0_0j1 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t1
private theorem n4351_0_0j2 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t2
private theorem n4351_0_0j3 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t3
private theorem n4351_0_0j5 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t5
private theorem n4351_0_0j6 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4351_0_0v (fun _ => activeSpan127) n4351_0_0t6
private theorem n4351_0_0j7 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t7
private theorem n4351_0_0j8 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t8
private theorem n4351_0_0j9 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4351_0_0v (by simp) n4351_0_0t9
private theorem n4351_0_0j4 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4351_valid endpointValue4352_valid endpointPass4351_4
private theorem n4351_0_0j10 : SpanFeatureComponent (atomOwner ⟨4351,by decide⟩) 127 (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4351_valid endpointValue4352_valid endpointPass4351_10
theorem atomReplay4351 : Numerics.SpanFeatureBounds (atomOwner ⟨4351,by decide⟩) (atomSpan ⟨4351,by decide⟩) (atomLeft ⟨4351,by decide⟩) (atomRight ⟨4351,by decide⟩) := by
  have hs : atomSpan ⟨4351,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4351,by decide⟩ = (⟨28789062587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4351,by decide⟩ = (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4351_0_0j0
  · exact n4351_0_0j1
  · exact n4351_0_0j2
  · exact n4351_0_0j3
  · exact n4351_0_0j4
  · exact n4351_0_0j5
  · exact n4351_0_0j6
  · exact n4351_0_0j7
  · exact n4351_0_0j8
  · exact n4351_0_0j9
  · exact n4351_0_0j10

theorem replayPart135 : CoversIndices AtomReplayed 4320 4352 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4320 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4320
  · intro h
    exact atomReplay4321
  · intro h
    exact atomReplay4322
  · intro h
    exact atomReplay4323
  · intro h
    exact atomReplay4324
  · intro h
    exact atomReplay4325
  · intro h
    exact atomReplay4326
  · intro h
    exact atomReplay4327
  · intro h
    exact atomReplay4328
  · intro h
    exact atomReplay4329
  · intro h
    exact atomReplay4330
  · intro h
    exact atomReplay4331
  · intro h
    exact atomReplay4332
  · intro h
    exact atomReplay4333
  · intro h
    exact atomReplay4334
  · intro h
    exact atomReplay4335
  · intro h
    exact atomReplay4336
  · intro h
    exact atomReplay4337
  · intro h
    exact atomReplay4338
  · intro h
    exact atomReplay4339
  · intro h
    exact atomReplay4340
  · intro h
    exact atomReplay4341
  · intro h
    exact atomReplay4342
  · intro h
    exact atomReplay4343
  · intro h
    exact atomReplay4344
  · intro h
    exact atomReplay4345
  · intro h
    exact atomReplay4346
  · intro h
    exact atomReplay4347
  · intro h
    exact atomReplay4348
  · intro h
    exact atomReplay4349
  · intro h
    exact atomReplay4350
  · intro h
    exact atomReplay4351
end Frankl.CertificateFeature
