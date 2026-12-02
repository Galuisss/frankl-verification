import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part101
import Frankl.CertificateFeatureReplay.Part099
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3232_0_0j0 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t0
private theorem n3232_0_0j1 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t1
private theorem n3232_0_0j2 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t2
private theorem n3232_0_0j3 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t3
private theorem n3232_0_0j5 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t5
private theorem n3232_0_0j6 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3232_0_0v (fun _ => activeSpan125) n3232_0_0t6
private theorem n3232_0_0j7 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t7
private theorem n3232_0_0j8 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t8
private theorem n3232_0_0j9 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3232_0_0v (by simp) n3232_0_0t9
private theorem n3232_0_0j4 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3232_valid endpointValue3233_valid endpointPass3232_4
private theorem n3232_0_0j10 : SpanFeatureComponent (atomOwner ⟨3232,by decide⟩) 125 (⟨42047369,67108864,by decide,by decide⟩ : ℚ) (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3232_valid endpointValue3233_valid endpointPass3232_10
theorem atomReplay3232 : Numerics.SpanFeatureBounds (atomOwner ⟨3232,by decide⟩) (atomSpan ⟨3232,by decide⟩) (atomLeft ⟨3232,by decide⟩) (atomRight ⟨3232,by decide⟩) := by
  have hs : atomSpan ⟨3232,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3232,by decide⟩ = (⟨42047369,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3232,by decide⟩ = (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3232_0_0j0
  · exact n3232_0_0j1
  · exact n3232_0_0j2
  · exact n3232_0_0j3
  · exact n3232_0_0j4
  · exact n3232_0_0j5
  · exact n3232_0_0j6
  · exact n3232_0_0j7
  · exact n3232_0_0j8
  · exact n3232_0_0j9
  · exact n3232_0_0j10
private theorem n3233_0_0j0 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t0
private theorem n3233_0_0j1 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t1
private theorem n3233_0_0j2 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t2
private theorem n3233_0_0j3 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t3
private theorem n3233_0_0j5 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t5
private theorem n3233_0_0j6 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3233_0_0v (fun _ => activeSpan125) n3233_0_0t6
private theorem n3233_0_0j7 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t7
private theorem n3233_0_0j8 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t8
private theorem n3233_0_0j9 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3233_0_0v (by simp) n3233_0_0t9
private theorem n3233_0_0j4 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3233_valid endpointValue3234_valid endpointPass3233_4
private theorem n3233_0_0j10 : SpanFeatureComponent (atomOwner ⟨3233,by decide⟩) 125 (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3233_valid endpointValue3234_valid endpointPass3233_10
theorem atomReplay3233 : Numerics.SpanFeatureBounds (atomOwner ⟨3233,by decide⟩) (atomSpan ⟨3233,by decide⟩) (atomLeft ⟨3233,by decide⟩) (atomRight ⟨3233,by decide⟩) := by
  have hs : atomSpan ⟨3233,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3233,by decide⟩ = (⟨3547798417,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3233,by decide⟩ = (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3233_0_0j0
  · exact n3233_0_0j1
  · exact n3233_0_0j2
  · exact n3233_0_0j3
  · exact n3233_0_0j4
  · exact n3233_0_0j5
  · exact n3233_0_0j6
  · exact n3233_0_0j7
  · exact n3233_0_0j8
  · exact n3233_0_0j9
  · exact n3233_0_0j10
private theorem n3234_0_0j0 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t0
private theorem n3234_0_0j1 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t1
private theorem n3234_0_0j2 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t2
private theorem n3234_0_0j3 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t3
private theorem n3234_0_0j5 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t5
private theorem n3234_0_0j6 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3234_0_0v (fun _ => activeSpan125) n3234_0_0t6
private theorem n3234_0_0j7 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t7
private theorem n3234_0_0j8 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t8
private theorem n3234_0_0j9 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3234_0_0v (by simp) n3234_0_0t9
private theorem n3234_0_0j4 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3234_valid endpointValue3235_valid endpointPass3234_4
private theorem n3234_0_0j10 : SpanFeatureComponent (atomOwner ⟨3234,by decide⟩) 125 (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) (⟨32081,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3234_valid endpointValue3235_valid endpointPass3234_10
theorem atomReplay3234 : Numerics.SpanFeatureBounds (atomOwner ⟨3234,by decide⟩) (atomSpan ⟨3234,by decide⟩) (atomLeft ⟨3234,by decide⟩) (atomRight ⟨3234,by decide⟩) := by
  have hs : atomSpan ⟨3234,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3234,by decide⟩ = (⟨5676560237,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3234,by decide⟩ = (⟨32081,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3234_0_0j0
  · exact n3234_0_0j1
  · exact n3234_0_0j2
  · exact n3234_0_0j3
  · exact n3234_0_0j4
  · exact n3234_0_0j5
  · exact n3234_0_0j6
  · exact n3234_0_0j7
  · exact n3234_0_0j8
  · exact n3234_0_0j9
  · exact n3234_0_0j10
private theorem n3235_0_0j0 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t0
private theorem n3235_0_0j1 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t1
private theorem n3235_0_0j2 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t2
private theorem n3235_0_0j3 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t3
private theorem n3235_0_0j5 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t5
private theorem n3235_0_0j6 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3235_0_0v (fun _ => activeSpan125) n3235_0_0t6
private theorem n3235_0_0j7 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t7
private theorem n3235_0_0j8 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t8
private theorem n3235_0_0j9 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3235_0_0v (by simp) n3235_0_0t9
private theorem n3235_0_0j4 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3235_valid endpointValue3236_valid endpointPass3235_4
private theorem n3235_0_0j10 : SpanFeatureComponent (atomOwner ⟨3235,by decide⟩) 125 (⟨32081,51200,by decide,by decide⟩ : ℚ) (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3235_valid endpointValue3236_valid endpointPass3235_10
theorem atomReplay3235 : Numerics.SpanFeatureBounds (atomOwner ⟨3235,by decide⟩) (atomSpan ⟨3235,by decide⟩) (atomLeft ⟨3235,by decide⟩) (atomRight ⟨3235,by decide⟩) := by
  have hs : atomSpan ⟨3235,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3235,by decide⟩ = (⟨32081,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3235,by decide⟩ = (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3235_0_0j0
  · exact n3235_0_0j1
  · exact n3235_0_0j2
  · exact n3235_0_0j3
  · exact n3235_0_0j4
  · exact n3235_0_0j5
  · exact n3235_0_0j6
  · exact n3235_0_0j7
  · exact n3235_0_0j8
  · exact n3235_0_0j9
  · exact n3235_0_0j10
private theorem n3236_0_0j0 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t0
private theorem n3236_0_0j1 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t1
private theorem n3236_0_0j2 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t2
private theorem n3236_0_0j3 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t3
private theorem n3236_0_0j5 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t5
private theorem n3236_0_0j6 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3236_0_0v (fun _ => activeSpan125) n3236_0_0t6
private theorem n3236_0_0j7 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t7
private theorem n3236_0_0j8 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t8
private theorem n3236_0_0j9 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3236_0_0v (by simp) n3236_0_0t9
private theorem n3236_0_0j4 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3236_valid endpointValue3237_valid endpointPass3236_4
private theorem n3236_0_0j10 : SpanFeatureComponent (atomOwner ⟨3236,by decide⟩) 125 (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) (⟨141920231,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3236_valid endpointValue3237_valid endpointPass3236_10
theorem atomReplay3236 : Numerics.SpanFeatureBounds (atomOwner ⟨3236,by decide⟩) (atomSpan ⟨3236,by decide⟩) (atomLeft ⟨3236,by decide⟩) (atomRight ⟨3236,by decide⟩) := by
  have hs : atomSpan ⟨3236,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3236,by decide⟩ = (⟨28383630623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3236,by decide⟩ = (⟨141920231,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3236_0_0j0
  · exact n3236_0_0j1
  · exact n3236_0_0j2
  · exact n3236_0_0j3
  · exact n3236_0_0j4
  · exact n3236_0_0j5
  · exact n3236_0_0j6
  · exact n3236_0_0j7
  · exact n3236_0_0j8
  · exact n3236_0_0j9
  · exact n3236_0_0j10
private theorem n3237_0_0j0 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t0
private theorem n3237_0_0j1 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t1
private theorem n3237_0_0j2 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t2
private theorem n3237_0_0j3 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t3
private theorem n3237_0_0j5 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t5
private theorem n3237_0_0j6 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3237_0_0v (fun _ => activeSpan125) n3237_0_0t6
private theorem n3237_0_0j7 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t7
private theorem n3237_0_0j8 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t8
private theorem n3237_0_0j9 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3237_0_0v (by simp) n3237_0_0t9
private theorem n3237_0_0j4 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3237_valid endpointValue3238_valid endpointPass3237_4
private theorem n3237_0_0j10 : SpanFeatureComponent (atomOwner ⟨3237,by decide⟩) 125 (⟨141920231,226492416,by decide,by decide⟩ : ℚ) (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3237_valid endpointValue3238_valid endpointPass3237_10
theorem atomReplay3237 : Numerics.SpanFeatureBounds (atomOwner ⟨3237,by decide⟩) (atomSpan ⟨3237,by decide⟩) (atomLeft ⟨3237,by decide⟩) (atomRight ⟨3237,by decide⟩) := by
  have hs : atomSpan ⟨3237,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3237,by decide⟩ = (⟨141920231,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3237,by decide⟩ = (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3237_0_0j0
  · exact n3237_0_0j1
  · exact n3237_0_0j2
  · exact n3237_0_0j3
  · exact n3237_0_0j4
  · exact n3237_0_0j5
  · exact n3237_0_0j6
  · exact n3237_0_0j7
  · exact n3237_0_0j8
  · exact n3237_0_0j9
  · exact n3237_0_0j10
private theorem n3238_0_0j0 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t0
private theorem n3238_0_0j1 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t1
private theorem n3238_0_0j2 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t2
private theorem n3238_0_0j3 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t3
private theorem n3238_0_0j5 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t5
private theorem n3238_0_0j6 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3238_0_0v (fun _ => activeSpan125) n3238_0_0t6
private theorem n3238_0_0j7 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t7
private theorem n3238_0_0j8 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t8
private theorem n3238_0_0j9 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3238_0_0v (by simp) n3238_0_0t9
private theorem n3238_0_0j4 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3238_valid endpointValue3239_valid endpointPass3238_4
private theorem n3238_0_0j10 : SpanFeatureComponent (atomOwner ⟨3238,by decide⟩) 125 (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) (⟨88702747,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3238_valid endpointValue3239_valid endpointPass3238_10
theorem atomReplay3238 : Numerics.SpanFeatureBounds (atomOwner ⟨3238,by decide⟩) (atomSpan ⟨3238,by decide⟩) (atomLeft ⟨3238,by decide⟩) (atomRight ⟨3238,by decide⟩) := by
  have hs : atomSpan ⟨3238,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3238,by decide⟩ = (⟨1051276383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3238,by decide⟩ = (⟨88702747,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3238_0_0j0
  · exact n3238_0_0j1
  · exact n3238_0_0j2
  · exact n3238_0_0j3
  · exact n3238_0_0j4
  · exact n3238_0_0j5
  · exact n3238_0_0j6
  · exact n3238_0_0j7
  · exact n3238_0_0j8
  · exact n3238_0_0j9
  · exact n3238_0_0j10
private theorem n3239_0_0j0 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t0
private theorem n3239_0_0j1 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t1
private theorem n3239_0_0j2 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t2
private theorem n3239_0_0j3 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t3
private theorem n3239_0_0j5 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t5
private theorem n3239_0_0j6 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3239_0_0v (fun _ => activeSpan125) n3239_0_0t6
private theorem n3239_0_0j7 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t7
private theorem n3239_0_0j8 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t8
private theorem n3239_0_0j9 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3239_0_0v (by simp) n3239_0_0t9
private theorem n3239_0_0j4 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3239_valid endpointValue3240_valid endpointPass3239_4
private theorem n3239_0_0j10 : SpanFeatureComponent (atomOwner ⟨3239,by decide⟩) 125 (⟨88702747,141557760,by decide,by decide⟩ : ℚ) (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3239_valid endpointValue3240_valid endpointPass3239_10
theorem atomReplay3239 : Numerics.SpanFeatureBounds (atomOwner ⟨3239,by decide⟩) (atomSpan ⟨3239,by decide⟩) (atomLeft ⟨3239,by decide⟩) (atomRight ⟨3239,by decide⟩) := by
  have hs : atomSpan ⟨3239,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3239,by decide⟩ = (⟨88702747,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3239,by decide⟩ = (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3239_0_0j0
  · exact n3239_0_0j1
  · exact n3239_0_0j2
  · exact n3239_0_0j3
  · exact n3239_0_0j4
  · exact n3239_0_0j5
  · exact n3239_0_0j6
  · exact n3239_0_0j7
  · exact n3239_0_0j8
  · exact n3239_0_0j9
  · exact n3239_0_0j10
private theorem n3240_0_0j0 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t0
private theorem n3240_0_0j1 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t1
private theorem n3240_0_0j2 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t2
private theorem n3240_0_0j3 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t3
private theorem n3240_0_0j5 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t5
private theorem n3240_0_0j6 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3240_0_0v (fun _ => activeSpan125) n3240_0_0t6
private theorem n3240_0_0j7 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t7
private theorem n3240_0_0j8 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t8
private theorem n3240_0_0j9 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3240_0_0v (by simp) n3240_0_0t9
private theorem n3240_0_0j4 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3240_valid endpointValue3241_valid endpointPass3240_4
private theorem n3240_0_0j10 : SpanFeatureComponent (atomOwner ⟨3240,by decide⟩) 125 (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) (⟨131415343,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3240_valid endpointValue3241_valid endpointPass3240_10
theorem atomReplay3240 : Numerics.SpanFeatureBounds (atomOwner ⟨3240,by decide⟩) (atomSpan ⟨3240,by decide⟩) (atomLeft ⟨3240,by decide⟩) (atomRight ⟨3240,by decide⟩) := by
  have hs : atomSpan ⟨3240,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3240,by decide⟩ = (⟨28385296291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3240,by decide⟩ = (⟨131415343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3240_0_0j0
  · exact n3240_0_0j1
  · exact n3240_0_0j2
  · exact n3240_0_0j3
  · exact n3240_0_0j4
  · exact n3240_0_0j5
  · exact n3240_0_0j6
  · exact n3240_0_0j7
  · exact n3240_0_0j8
  · exact n3240_0_0j9
  · exact n3240_0_0j10
private theorem n3241_0_0j0 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t0
private theorem n3241_0_0j1 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t1
private theorem n3241_0_0j2 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t2
private theorem n3241_0_0j3 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t3
private theorem n3241_0_0j5 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t5
private theorem n3241_0_0j6 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3241_0_0v (fun _ => activeSpan125) n3241_0_0t6
private theorem n3241_0_0j7 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t7
private theorem n3241_0_0j8 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t8
private theorem n3241_0_0j9 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3241_0_0v (by simp) n3241_0_0t9
private theorem n3241_0_0j4 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3241_valid endpointValue3242_valid endpointPass3241_4
private theorem n3241_0_0j10 : SpanFeatureComponent (atomOwner ⟨3241,by decide⟩) 125 (⟨131415343,209715200,by decide,by decide⟩ : ℚ) (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3241_valid endpointValue3242_valid endpointPass3241_10
theorem atomReplay3241 : Numerics.SpanFeatureBounds (atomOwner ⟨3241,by decide⟩) (atomSpan ⟨3241,by decide⟩) (atomLeft ⟨3241,by decide⟩) (atomRight ⟨3241,by decide⟩) := by
  have hs : atomSpan ⟨3241,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3241,by decide⟩ = (⟨131415343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3241,by decide⟩ = (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3241_0_0j0
  · exact n3241_0_0j1
  · exact n3241_0_0j2
  · exact n3241_0_0j3
  · exact n3241_0_0j4
  · exact n3241_0_0j5
  · exact n3241_0_0j6
  · exact n3241_0_0j7
  · exact n3241_0_0j8
  · exact n3241_0_0j9
  · exact n3241_0_0j10
private theorem n3242_0_0j0 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t0
private theorem n3242_0_0j1 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t1
private theorem n3242_0_0j2 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t2
private theorem n3242_0_0j3 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t3
private theorem n3242_0_0j5 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t5
private theorem n3242_0_0j6 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3242_0_0v (fun _ => activeSpan125) n3242_0_0t6
private theorem n3242_0_0j7 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t7
private theorem n3242_0_0j8 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t8
private theorem n3242_0_0j9 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3242_0_0v (by simp) n3242_0_0t9
private theorem n3242_0_0j4 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3242_valid endpointValue3243_valid endpointPass3242_4
private theorem n3242_0_0j10 : SpanFeatureComponent (atomOwner ⟨3242,by decide⟩) 125 (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) (⟨55442483,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3242_valid endpointValue3243_valid endpointPass3242_10
theorem atomReplay3242 : Numerics.SpanFeatureBounds (atomOwner ⟨3242,by decide⟩) (atomSpan ⟨3242,by decide⟩) (atomLeft ⟨3242,by decide⟩) (atomRight ⟨3242,by decide⟩) := by
  have hs : atomSpan ⟨3242,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3242,by decide⟩ = (⟨1135445297,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3242,by decide⟩ = (⟨55442483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3242_0_0j0
  · exact n3242_0_0j1
  · exact n3242_0_0j2
  · exact n3242_0_0j3
  · exact n3242_0_0j4
  · exact n3242_0_0j5
  · exact n3242_0_0j6
  · exact n3242_0_0j7
  · exact n3242_0_0j8
  · exact n3242_0_0j9
  · exact n3242_0_0j10
private theorem n3243_0_0j0 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t0
private theorem n3243_0_0j1 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t1
private theorem n3243_0_0j2 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t2
private theorem n3243_0_0j3 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t3
private theorem n3243_0_0j5 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t5
private theorem n3243_0_0j6 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3243_0_0v (fun _ => activeSpan125) n3243_0_0t6
private theorem n3243_0_0j7 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t7
private theorem n3243_0_0j8 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t8
private theorem n3243_0_0j9 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3243_0_0v (by simp) n3243_0_0t9
private theorem n3243_0_0j4 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3243_valid endpointValue3244_valid endpointPass3243_4
private theorem n3243_0_0j10 : SpanFeatureComponent (atomOwner ⟨3243,by decide⟩) 125 (⟨55442483,88473600,by decide,by decide⟩ : ℚ) (⟨210273857,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3243_valid endpointValue3244_valid endpointPass3243_10
theorem atomReplay3243 : Numerics.SpanFeatureBounds (atomOwner ⟨3243,by decide⟩) (atomSpan ⟨3243,by decide⟩) (atomLeft ⟨3243,by decide⟩) (atomRight ⟨3243,by decide⟩) := by
  have hs : atomSpan ⟨3243,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3243,by decide⟩ = (⟨55442483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3243,by decide⟩ = (⟨210273857,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3243_0_0j0
  · exact n3243_0_0j1
  · exact n3243_0_0j2
  · exact n3243_0_0j3
  · exact n3243_0_0j4
  · exact n3243_0_0j5
  · exact n3243_0_0j6
  · exact n3243_0_0j7
  · exact n3243_0_0j8
  · exact n3243_0_0j9
  · exact n3243_0_0j10
private theorem n3244_0_0j0 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t0
private theorem n3244_0_0j1 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t1
private theorem n3244_0_0j2 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t2
private theorem n3244_0_0j3 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t3
private theorem n3244_0_0j5 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t5
private theorem n3244_0_0j6 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3244_0_0v (fun _ => activeSpan125) n3244_0_0t6
private theorem n3244_0_0j7 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t7
private theorem n3244_0_0j8 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t8
private theorem n3244_0_0j9 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3244_0_0v (by simp) n3244_0_0t9
private theorem n3244_0_0j4 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3244_valid endpointValue3245_valid endpointPass3244_4
private theorem n3244_0_0j10 : SpanFeatureComponent (atomOwner ⟨3244,by decide⟩) 125 (⟨210273857,335544320,by decide,by decide⟩ : ℚ) (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3244_valid endpointValue3245_valid endpointPass3244_10
theorem atomReplay3244 : Numerics.SpanFeatureBounds (atomOwner ⟨3244,by decide⟩) (atomSpan ⟨3244,by decide⟩) (atomLeft ⟨3244,by decide⟩) (atomRight ⟨3244,by decide⟩) := by
  have hs : atomSpan ⟨3244,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3244,by decide⟩ = (⟨210273857,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3244,by decide⟩ = (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3244_0_0j0
  · exact n3244_0_0j1
  · exact n3244_0_0j2
  · exact n3244_0_0j3
  · exact n3244_0_0j4
  · exact n3244_0_0j5
  · exact n3244_0_0j6
  · exact n3244_0_0j7
  · exact n3244_0_0j8
  · exact n3244_0_0j9
  · exact n3244_0_0j10
private theorem n3245_0_0j0 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t0
private theorem n3245_0_0j1 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t1
private theorem n3245_0_0j2 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t2
private theorem n3245_0_0j3 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t3
private theorem n3245_0_0j5 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t5
private theorem n3245_0_0j6 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3245_0_0v (fun _ => activeSpan125) n3245_0_0t6
private theorem n3245_0_0j7 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t7
private theorem n3245_0_0j8 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t8
private theorem n3245_0_0j9 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3245_0_0v (by simp) n3245_0_0t9
private theorem n3245_0_0j4 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3245_valid endpointValue3246_valid endpointPass3245_4
private theorem n3245_0_0j10 : SpanFeatureComponent (atomOwner ⟨3245,by decide⟩) 125 (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3245_valid endpointValue3246_valid endpointPass3245_10
theorem atomReplay3245 : Numerics.SpanFeatureBounds (atomOwner ⟨3245,by decide⟩) (atomSpan ⟨3245,by decide⟩) (atomLeft ⟨3245,by decide⟩) (atomRight ⟨3245,by decide⟩) := by
  have hs : atomSpan ⟨3245,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3245,by decide⟩ = (⟨3548423827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3245,by decide⟩ = (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3245_0_0j0
  · exact n3245_0_0j1
  · exact n3245_0_0j2
  · exact n3245_0_0j3
  · exact n3245_0_0j4
  · exact n3245_0_0j5
  · exact n3245_0_0j6
  · exact n3245_0_0j7
  · exact n3245_0_0j8
  · exact n3245_0_0j9
  · exact n3245_0_0j10
private theorem n3246_0_0j0 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t0
private theorem n3246_0_0j1 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t1
private theorem n3246_0_0j2 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t2
private theorem n3246_0_0j3 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t3
private theorem n3246_0_0j5 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t5
private theorem n3246_0_0j6 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3246_0_0v (fun _ => activeSpan125) n3246_0_0t6
private theorem n3246_0_0j7 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t7
private theorem n3246_0_0j8 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t8
private theorem n3246_0_0j9 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3246_0_0v (by simp) n3246_0_0t9
private theorem n3246_0_0j4 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3246_valid endpointValue3247_valid endpointPass3246_4
private theorem n3246_0_0j10 : SpanFeatureComponent (atomOwner ⟨3246,by decide⟩) 125 (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) (⟨657135,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3246_valid endpointValue3247_valid endpointPass3246_10
theorem atomReplay3246 : Numerics.SpanFeatureBounds (atomOwner ⟨3246,by decide⟩) (atomSpan ⟨3246,by decide⟩) (atomLeft ⟨3246,by decide⟩) (atomRight ⟨3246,by decide⟩) := by
  have hs : atomSpan ⟨3246,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3246,by decide⟩ = (⟨28387811053,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3246,by decide⟩ = (⟨657135,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3246_0_0j0
  · exact n3246_0_0j1
  · exact n3246_0_0j2
  · exact n3246_0_0j3
  · exact n3246_0_0j4
  · exact n3246_0_0j5
  · exact n3246_0_0j6
  · exact n3246_0_0j7
  · exact n3246_0_0j8
  · exact n3246_0_0j9
  · exact n3246_0_0j10
private theorem n3247_0_0j0 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t0
private theorem n3247_0_0j1 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t1
private theorem n3247_0_0j2 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t2
private theorem n3247_0_0j3 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t3
private theorem n3247_0_0j5 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t5
private theorem n3247_0_0j6 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3247_0_0v (fun _ => activeSpan125) n3247_0_0t6
private theorem n3247_0_0j7 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t7
private theorem n3247_0_0j8 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t8
private theorem n3247_0_0j9 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3247_0_0v (by simp) n3247_0_0t9
private theorem n3247_0_0j4 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3247_valid endpointValue3248_valid endpointPass3247_4
private theorem n3247_0_0j10 : SpanFeatureComponent (atomOwner ⟨3247,by decide⟩) 125 (⟨657135,1048576,by decide,by decide⟩ : ℚ) (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3247_valid endpointValue3248_valid endpointPass3247_10
theorem atomReplay3247 : Numerics.SpanFeatureBounds (atomOwner ⟨3247,by decide⟩) (atomSpan ⟨3247,by decide⟩) (atomLeft ⟨3247,by decide⟩) (atomRight ⟨3247,by decide⟩) := by
  have hs : atomSpan ⟨3247,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3247,by decide⟩ = (⟨657135,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3247,by decide⟩ = (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3247_0_0j0
  · exact n3247_0_0j1
  · exact n3247_0_0j2
  · exact n3247_0_0j3
  · exact n3247_0_0j4
  · exact n3247_0_0j5
  · exact n3247_0_0j6
  · exact n3247_0_0j7
  · exact n3247_0_0j8
  · exact n3247_0_0j9
  · exact n3247_0_0j10
private theorem n3248_0_0j0 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t0
private theorem n3248_0_0j1 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t1
private theorem n3248_0_0j2 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t2
private theorem n3248_0_0j3 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t3
private theorem n3248_0_0j5 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t5
private theorem n3248_0_0j6 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3248_0_0v (fun _ => activeSpan125) n3248_0_0t6
private theorem n3248_0_0j7 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t7
private theorem n3248_0_0j8 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t8
private theorem n3248_0_0j9 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3248_0_0v (by simp) n3248_0_0t9
private theorem n3248_0_0j4 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3248_valid endpointValue3249_valid endpointPass3248_4
private theorem n3248_0_0j10 : SpanFeatureComponent (atomOwner ⟨3248,by decide⟩) 125 (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) (⟨141945377,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3248_valid endpointValue3249_valid endpointPass3248_10
theorem atomReplay3248 : Numerics.SpanFeatureBounds (atomOwner ⟨3248,by decide⟩) (atomSpan ⟨3248,by decide⟩) (atomLeft ⟨3248,by decide⟩) (atomRight ⟨3248,by decide⟩) := by
  have hs : atomSpan ⟨3248,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3248,by decide⟩ = (⟨28388653451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3248,by decide⟩ = (⟨141945377,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3248_0_0j0
  · exact n3248_0_0j1
  · exact n3248_0_0j2
  · exact n3248_0_0j3
  · exact n3248_0_0j4
  · exact n3248_0_0j5
  · exact n3248_0_0j6
  · exact n3248_0_0j7
  · exact n3248_0_0j8
  · exact n3248_0_0j9
  · exact n3248_0_0j10
private theorem n3249_0_0j0 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t0
private theorem n3249_0_0j1 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t1
private theorem n3249_0_0j2 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t2
private theorem n3249_0_0j3 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t3
private theorem n3249_0_0j5 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t5
private theorem n3249_0_0j6 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3249_0_0v (fun _ => activeSpan125) n3249_0_0t6
private theorem n3249_0_0j7 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t7
private theorem n3249_0_0j8 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t8
private theorem n3249_0_0j9 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3249_0_0v (by simp) n3249_0_0t9
private theorem n3249_0_0j4 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3249_valid endpointValue3250_valid endpointPass3249_4
private theorem n3249_0_0j10 : SpanFeatureComponent (atomOwner ⟨3249,by decide⟩) 125 (⟨141945377,226492416,by decide,by decide⟩ : ℚ) (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3249_valid endpointValue3250_valid endpointPass3249_10
theorem atomReplay3249 : Numerics.SpanFeatureBounds (atomOwner ⟨3249,by decide⟩) (atomSpan ⟨3249,by decide⟩) (atomLeft ⟨3249,by decide⟩) (atomRight ⟨3249,by decide⟩) := by
  have hs : atomSpan ⟨3249,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3249,by decide⟩ = (⟨141945377,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3249,by decide⟩ = (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3249_0_0j0
  · exact n3249_0_0j1
  · exact n3249_0_0j2
  · exact n3249_0_0j3
  · exact n3249_0_0j4
  · exact n3249_0_0j5
  · exact n3249_0_0j6
  · exact n3249_0_0j7
  · exact n3249_0_0j8
  · exact n3249_0_0j9
  · exact n3249_0_0j10
private theorem n3250_0_0j0 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t0
private theorem n3250_0_0j1 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t1
private theorem n3250_0_0j2 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t2
private theorem n3250_0_0j3 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t3
private theorem n3250_0_0j5 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t5
private theorem n3250_0_0j6 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3250_0_0v (fun _ => activeSpan125) n3250_0_0t6
private theorem n3250_0_0j7 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t7
private theorem n3250_0_0j8 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t8
private theorem n3250_0_0j9 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3250_0_0v (by simp) n3250_0_0t9
private theorem n3250_0_0j4 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3250_valid endpointValue3251_valid endpointPass3250_4
private theorem n3250_0_0j10 : SpanFeatureComponent (atomOwner ⟨3250,by decide⟩) 125 (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) (⟨6931133,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3250_valid endpointValue3251_valid endpointPass3250_10
theorem atomReplay3250 : Numerics.SpanFeatureBounds (atomOwner ⟨3250,by decide⟩) (atomSpan ⟨3250,by decide⟩) (atomLeft ⟨3250,by decide⟩) (atomRight ⟨3250,by decide⟩) := by
  have hs : atomSpan ⟨3250,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3250,by decide⟩ = (⟨1051462883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3250,by decide⟩ = (⟨6931133,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3250_0_0j0
  · exact n3250_0_0j1
  · exact n3250_0_0j2
  · exact n3250_0_0j3
  · exact n3250_0_0j4
  · exact n3250_0_0j5
  · exact n3250_0_0j6
  · exact n3250_0_0j7
  · exact n3250_0_0j8
  · exact n3250_0_0j9
  · exact n3250_0_0j10
private theorem n3251_0_0j0 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t0
private theorem n3251_0_0j1 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t1
private theorem n3251_0_0j2 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t2
private theorem n3251_0_0j3 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t3
private theorem n3251_0_0j5 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t5
private theorem n3251_0_0j6 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3251_0_0v (fun _ => activeSpan125) n3251_0_0t6
private theorem n3251_0_0j7 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t7
private theorem n3251_0_0j8 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t8
private theorem n3251_0_0j9 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3251_0_0v (by simp) n3251_0_0t9
private theorem n3251_0_0j4 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3251_valid endpointValue3252_valid endpointPass3251_4
private theorem n3251_0_0j10 : SpanFeatureComponent (atomOwner ⟨3251,by decide⟩) 125 (⟨6931133,11059200,by decide,by decide⟩ : ℚ) (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3251_valid endpointValue3252_valid endpointPass3251_10
theorem atomReplay3251 : Numerics.SpanFeatureBounds (atomOwner ⟨3251,by decide⟩) (atomSpan ⟨3251,by decide⟩) (atomLeft ⟨3251,by decide⟩) (atomRight ⟨3251,by decide⟩) := by
  have hs : atomSpan ⟨3251,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3251,by decide⟩ = (⟨6931133,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3251,by decide⟩ = (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3251_0_0j0
  · exact n3251_0_0j1
  · exact n3251_0_0j2
  · exact n3251_0_0j3
  · exact n3251_0_0j4
  · exact n3251_0_0j5
  · exact n3251_0_0j6
  · exact n3251_0_0j7
  · exact n3251_0_0j8
  · exact n3251_0_0j9
  · exact n3251_0_0j10
private theorem n3252_0_0j0 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t0
private theorem n3252_0_0j1 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t1
private theorem n3252_0_0j2 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t2
private theorem n3252_0_0j3 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t3
private theorem n3252_0_0j5 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t5
private theorem n3252_0_0j6 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3252_0_0v (fun _ => activeSpan125) n3252_0_0t6
private theorem n3252_0_0j7 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t7
private theorem n3252_0_0j8 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t8
private theorem n3252_0_0j9 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3252_0_0v (by simp) n3252_0_0t9
private theorem n3252_0_0j4 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3252_valid endpointValue3253_valid endpointPass3252_4
private theorem n3252_0_0j10 : SpanFeatureComponent (atomOwner ⟨3252,by decide⟩) 125 (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) (⟨131438741,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3252_valid endpointValue3253_valid endpointPass3252_10
theorem atomReplay3252 : Numerics.SpanFeatureBounds (atomOwner ⟨3252,by decide⟩) (atomSpan ⟨3252,by decide⟩) (atomLeft ⟨3252,by decide⟩) (atomRight ⟨3252,by decide⟩) := by
  have hs : atomSpan ⟨3252,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3252,by decide⟩ = (⟨1135613767,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3252,by decide⟩ = (⟨131438741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3252_0_0j0
  · exact n3252_0_0j1
  · exact n3252_0_0j2
  · exact n3252_0_0j3
  · exact n3252_0_0j4
  · exact n3252_0_0j5
  · exact n3252_0_0j6
  · exact n3252_0_0j7
  · exact n3252_0_0j8
  · exact n3252_0_0j9
  · exact n3252_0_0j10
private theorem n3253_0_0j0 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t0
private theorem n3253_0_0j1 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t1
private theorem n3253_0_0j2 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t2
private theorem n3253_0_0j3 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t3
private theorem n3253_0_0j5 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t5
private theorem n3253_0_0j6 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3253_0_0v (fun _ => activeSpan125) n3253_0_0t6
private theorem n3253_0_0j7 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t7
private theorem n3253_0_0j8 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t8
private theorem n3253_0_0j9 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3253_0_0v (by simp) n3253_0_0t9
private theorem n3253_0_0j4 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3253_valid endpointValue3254_valid endpointPass3253_4
private theorem n3253_0_0j10 : SpanFeatureComponent (atomOwner ⟨3253,by decide⟩) 125 (⟨131438741,209715200,by decide,by decide⟩ : ℚ) (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3253_valid endpointValue3254_valid endpointPass3253_10
theorem atomReplay3253 : Numerics.SpanFeatureBounds (atomOwner ⟨3253,by decide⟩) (atomSpan ⟨3253,by decide⟩) (atomLeft ⟨3253,by decide⟩) (atomRight ⟨3253,by decide⟩) := by
  have hs : atomSpan ⟨3253,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3253,by decide⟩ = (⟨131438741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3253,by decide⟩ = (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3253_0_0j0
  · exact n3253_0_0j1
  · exact n3253_0_0j2
  · exact n3253_0_0j3
  · exact n3253_0_0j4
  · exact n3253_0_0j5
  · exact n3253_0_0j6
  · exact n3253_0_0j7
  · exact n3253_0_0j8
  · exact n3253_0_0j9
  · exact n3253_0_0j10
private theorem n3254_0_0j0 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t0
private theorem n3254_0_0j1 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t1
private theorem n3254_0_0j2 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t2
private theorem n3254_0_0j3 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t3
private theorem n3254_0_0j5 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t5
private theorem n3254_0_0j6 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3254_0_0v (fun _ => activeSpan125) n3254_0_0t6
private theorem n3254_0_0j7 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t7
private theorem n3254_0_0j8 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t8
private theorem n3254_0_0j9 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3254_0_0v (by simp) n3254_0_0t9
private theorem n3254_0_0j4 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3254_valid endpointValue3255_valid endpointPass3254_4
private theorem n3254_0_0j10 : SpanFeatureComponent (atomOwner ⟨3254,by decide⟩) 125 (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) (⟨443619019,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3254_valid endpointValue3255_valid endpointPass3254_10
theorem atomReplay3254 : Numerics.SpanFeatureBounds (atomOwner ⟨3254,by decide⟩) (atomSpan ⟨3254,by decide⟩) (atomLeft ⟨3254,by decide⟩) (atomRight ⟨3254,by decide⟩) := by
  have hs : atomSpan ⟨3254,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3254,by decide⟩ = (⟨5678238481,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3254,by decide⟩ = (⟨443619019,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3254_0_0j0
  · exact n3254_0_0j1
  · exact n3254_0_0j2
  · exact n3254_0_0j3
  · exact n3254_0_0j4
  · exact n3254_0_0j5
  · exact n3254_0_0j6
  · exact n3254_0_0j7
  · exact n3254_0_0j8
  · exact n3254_0_0j9
  · exact n3254_0_0j10
private theorem n3255_0_0j0 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t0
private theorem n3255_0_0j1 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t1
private theorem n3255_0_0j2 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t2
private theorem n3255_0_0j3 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t3
private theorem n3255_0_0j5 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t5
private theorem n3255_0_0j6 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3255_0_0v (fun _ => activeSpan125) n3255_0_0t6
private theorem n3255_0_0j7 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t7
private theorem n3255_0_0j8 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t8
private theorem n3255_0_0j9 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3255_0_0v (by simp) n3255_0_0t9
private theorem n3255_0_0j4 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3255_valid endpointValue3256_valid endpointPass3255_4
private theorem n3255_0_0j10 : SpanFeatureComponent (atomOwner ⟨3255,by decide⟩) 125 (⟨443619019,707788800,by decide,by decide⟩ : ℚ) (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3255_valid endpointValue3256_valid endpointPass3255_10
theorem atomReplay3255 : Numerics.SpanFeatureBounds (atomOwner ⟨3255,by decide⟩) (atomSpan ⟨3255,by decide⟩) (atomLeft ⟨3255,by decide⟩) (atomRight ⟨3255,by decide⟩) := by
  have hs : atomSpan ⟨3255,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3255,by decide⟩ = (⟨443619019,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3255,by decide⟩ = (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3255_0_0j0
  · exact n3255_0_0j1
  · exact n3255_0_0j2
  · exact n3255_0_0j3
  · exact n3255_0_0j4
  · exact n3255_0_0j5
  · exact n3255_0_0j6
  · exact n3255_0_0j7
  · exact n3255_0_0j8
  · exact n3255_0_0j9
  · exact n3255_0_0j10
private theorem n3256_0_0j0 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t0
private theorem n3256_0_0j1 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t1
private theorem n3256_0_0j2 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t2
private theorem n3256_0_0j3 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t3
private theorem n3256_0_0j5 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t5
private theorem n3256_0_0j6 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3256_0_0v (fun _ => activeSpan125) n3256_0_0t6
private theorem n3256_0_0j7 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t7
private theorem n3256_0_0j8 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t8
private theorem n3256_0_0j9 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3256_0_0v (by simp) n3256_0_0t9
private theorem n3256_0_0j4 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3256_valid endpointValue3257_valid endpointPass3256_4
private theorem n3256_0_0j10 : SpanFeatureComponent (atomOwner ⟨3256,by decide⟩) 125 (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) (⟨141962341,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3256_valid endpointValue3257_valid endpointPass3256_10
theorem atomReplay3256 : Numerics.SpanFeatureBounds (atomOwner ⟨3256,by decide⟩) (atomSpan ⟨3256,by decide⟩) (atomLeft ⟨3256,by decide⟩) (atomRight ⟨3256,by decide⟩) := by
  have hs : atomSpan ⟨3256,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3256,by decide⟩ = (⟨1051557129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3256,by decide⟩ = (⟨141962341,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3256_0_0j0
  · exact n3256_0_0j1
  · exact n3256_0_0j2
  · exact n3256_0_0j3
  · exact n3256_0_0j4
  · exact n3256_0_0j5
  · exact n3256_0_0j6
  · exact n3256_0_0j7
  · exact n3256_0_0j8
  · exact n3256_0_0j9
  · exact n3256_0_0j10
private theorem n3257_0_0j0 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t0
private theorem n3257_0_0j1 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t1
private theorem n3257_0_0j2 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t2
private theorem n3257_0_0j3 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t3
private theorem n3257_0_0j5 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t5
private theorem n3257_0_0j6 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3257_0_0v (fun _ => activeSpan125) n3257_0_0t6
private theorem n3257_0_0j7 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t7
private theorem n3257_0_0j8 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t8
private theorem n3257_0_0j9 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3257_0_0v (by simp) n3257_0_0t9
private theorem n3257_0_0j4 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3257_valid endpointValue3258_valid endpointPass3257_4
private theorem n3257_0_0j10 : SpanFeatureComponent (atomOwner ⟨3257,by decide⟩) 125 (⟨141962341,226492416,by decide,by decide⟩ : ℚ) (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3257_valid endpointValue3258_valid endpointPass3257_10
theorem atomReplay3257 : Numerics.SpanFeatureBounds (atomOwner ⟨3257,by decide⟩) (atomSpan ⟨3257,by decide⟩) (atomLeft ⟨3257,by decide⟩) (atomRight ⟨3257,by decide⟩) := by
  have hs : atomSpan ⟨3257,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3257,by decide⟩ = (⟨141962341,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3257,by decide⟩ = (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3257_0_0j0
  · exact n3257_0_0j1
  · exact n3257_0_0j2
  · exact n3257_0_0j3
  · exact n3257_0_0j4
  · exact n3257_0_0j5
  · exact n3257_0_0j6
  · exact n3257_0_0j7
  · exact n3257_0_0j8
  · exact n3257_0_0j9
  · exact n3257_0_0j10
private theorem n3258_0_0j0 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t0
private theorem n3258_0_0j1 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t1
private theorem n3258_0_0j2 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t2
private theorem n3258_0_0j3 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t3
private theorem n3258_0_0j5 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t5
private theorem n3258_0_0j6 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3258_0_0v (fun _ => activeSpan125) n3258_0_0t6
private theorem n3258_0_0j7 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t7
private theorem n3258_0_0j8 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t8
private theorem n3258_0_0j9 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3258_0_0v (by simp) n3258_0_0t9
private theorem n3258_0_0j4 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3258_valid endpointValue3259_valid endpointPass3258_4
private theorem n3258_0_0j10 : SpanFeatureComponent (atomOwner ⟨3258,by decide⟩) 125 (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) (⟨410783,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3258_valid endpointValue3259_valid endpointPass3258_10
theorem atomReplay3258 : Numerics.SpanFeatureBounds (atomOwner ⟨3258,by decide⟩) (atomSpan ⟨3258,by decide⟩) (atomLeft ⟨3258,by decide⟩) (atomRight ⟨3258,by decide⟩) := by
  have hs : atomSpan ⟨3258,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3258,by decide⟩ = (⟨28392894361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3258,by decide⟩ = (⟨410783,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3258_0_0j0
  · exact n3258_0_0j1
  · exact n3258_0_0j2
  · exact n3258_0_0j3
  · exact n3258_0_0j4
  · exact n3258_0_0j5
  · exact n3258_0_0j6
  · exact n3258_0_0j7
  · exact n3258_0_0j8
  · exact n3258_0_0j9
  · exact n3258_0_0j10
private theorem n3259_0_0j0 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t0
private theorem n3259_0_0j1 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t1
private theorem n3259_0_0j2 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t2
private theorem n3259_0_0j3 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t3
private theorem n3259_0_0j5 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t5
private theorem n3259_0_0j6 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3259_0_0v (fun _ => activeSpan125) n3259_0_0t6
private theorem n3259_0_0j7 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t7
private theorem n3259_0_0j8 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t8
private theorem n3259_0_0j9 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3259_0_0v (by simp) n3259_0_0t9
private theorem n3259_0_0j4 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3259_valid endpointValue3260_valid endpointPass3259_4
private theorem n3259_0_0j10 : SpanFeatureComponent (atomOwner ⟨3259,by decide⟩) 125 (⟨410783,655360,by decide,by decide⟩ : ℚ) (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3259_valid endpointValue3260_valid endpointPass3259_10
theorem atomReplay3259 : Numerics.SpanFeatureBounds (atomOwner ⟨3259,by decide⟩) (atomSpan ⟨3259,by decide⟩) (atomLeft ⟨3259,by decide⟩) (atomRight ⟨3259,by decide⟩) := by
  have hs : atomSpan ⟨3259,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3259,by decide⟩ = (⟨410783,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3259,by decide⟩ = (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3259_0_0j0
  · exact n3259_0_0j1
  · exact n3259_0_0j2
  · exact n3259_0_0j3
  · exact n3259_0_0j4
  · exact n3259_0_0j5
  · exact n3259_0_0j6
  · exact n3259_0_0j7
  · exact n3259_0_0j8
  · exact n3259_0_0j9
  · exact n3259_0_0j10
private theorem n3260_0_0j0 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t0
private theorem n3260_0_0j1 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t1
private theorem n3260_0_0j2 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t2
private theorem n3260_0_0j3 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t3
private theorem n3260_0_0j5 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t5
private theorem n3260_0_0j6 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3260_0_0v (fun _ => activeSpan125) n3260_0_0t6
private theorem n3260_0_0j7 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t7
private theorem n3260_0_0j8 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t8
private theorem n3260_0_0j9 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3260_0_0v (by simp) n3260_0_0t9
private theorem n3260_0_0j4 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3260_valid endpointValue3261_valid endpointPass3260_4
private theorem n3260_0_0j10 : SpanFeatureComponent (atomOwner ⟨3260,by decide⟩) 125 (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3260_valid endpointValue3261_valid endpointPass3260_10
theorem atomReplay3260 : Numerics.SpanFeatureBounds (atomOwner ⟨3260,by decide⟩) (atomSpan ⟨3260,by decide⟩) (atomLeft ⟨3260,by decide⟩) (atomRight ⟨3260,by decide⟩) := by
  have hs : atomSpan ⟨3260,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3260,by decide⟩ = (⟨28393747991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3260,by decide⟩ = (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3260_0_0j0
  · exact n3260_0_0j1
  · exact n3260_0_0j2
  · exact n3260_0_0j3
  · exact n3260_0_0j4
  · exact n3260_0_0j5
  · exact n3260_0_0j6
  · exact n3260_0_0j7
  · exact n3260_0_0j8
  · exact n3260_0_0j9
  · exact n3260_0_0j10
private theorem n3261_0_0j0 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t0
private theorem n3261_0_0j1 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t1
private theorem n3261_0_0j2 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t2
private theorem n3261_0_0j3 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t3
private theorem n3261_0_0j5 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t5
private theorem n3261_0_0j6 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3261_0_0v (fun _ => activeSpan125) n3261_0_0t6
private theorem n3261_0_0j7 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t7
private theorem n3261_0_0j8 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t8
private theorem n3261_0_0j9 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3261_0_0v (by simp) n3261_0_0t9
private theorem n3261_0_0j4 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3261_valid endpointValue3262_valid endpointPass3261_4
private theorem n3261_0_0j10 : SpanFeatureComponent (atomOwner ⟨3261,by decide⟩) 125 (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) (⟨42066079,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3261_valid endpointValue3262_valid endpointPass3261_10
theorem atomReplay3261 : Numerics.SpanFeatureBounds (atomOwner ⟨3261,by decide⟩) (atomSpan ⟨3261,by decide⟩) (atomLeft ⟨3261,by decide⟩) (atomRight ⟨3261,by decide⟩) := by
  have hs : atomSpan ⟨3261,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3261,by decide⟩ = (⟨3549271931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3261,by decide⟩ = (⟨42066079,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3261_0_0j0
  · exact n3261_0_0j1
  · exact n3261_0_0j2
  · exact n3261_0_0j3
  · exact n3261_0_0j4
  · exact n3261_0_0j5
  · exact n3261_0_0j6
  · exact n3261_0_0j7
  · exact n3261_0_0j8
  · exact n3261_0_0j9
  · exact n3261_0_0j10
private theorem n3262_0_0j0 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t0
private theorem n3262_0_0j1 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t1
private theorem n3262_0_0j2 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t2
private theorem n3262_0_0j3 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t3
private theorem n3262_0_0j5 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t5
private theorem n3262_0_0j6 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3262_0_0v (fun _ => activeSpan125) n3262_0_0t6
private theorem n3262_0_0j7 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t7
private theorem n3262_0_0j8 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t8
private theorem n3262_0_0j9 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3262_0_0v (by simp) n3262_0_0t9
private theorem n3262_0_0j4 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3262_valid endpointValue3263_valid endpointPass3262_4
private theorem n3262_0_0j10 : SpanFeatureComponent (atomOwner ⟨3262,by decide⟩) 125 (⟨42066079,67108864,by decide,by decide⟩ : ℚ) (⟨443672369,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3262_valid endpointValue3263_valid endpointPass3262_10
theorem atomReplay3262 : Numerics.SpanFeatureBounds (atomOwner ⟨3262,by decide⟩) (atomSpan ⟨3262,by decide⟩) (atomLeft ⟨3262,by decide⟩) (atomRight ⟨3262,by decide⟩) := by
  have hs : atomSpan ⟨3262,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3262,by decide⟩ = (⟨42066079,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3262,by decide⟩ = (⟨443672369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3262_0_0j0
  · exact n3262_0_0j1
  · exact n3262_0_0j2
  · exact n3262_0_0j3
  · exact n3262_0_0j4
  · exact n3262_0_0j5
  · exact n3262_0_0j6
  · exact n3262_0_0j7
  · exact n3262_0_0j8
  · exact n3262_0_0j9
  · exact n3262_0_0j10
private theorem n3263_0_0j0 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t0
private theorem n3263_0_0j1 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t1
private theorem n3263_0_0j2 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t2
private theorem n3263_0_0j3 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t3
private theorem n3263_0_0j5 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t5
private theorem n3263_0_0j6 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3263_0_0v (fun _ => activeSpan125) n3263_0_0t6
private theorem n3263_0_0j7 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t7
private theorem n3263_0_0j8 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t8
private theorem n3263_0_0j9 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3263_0_0v (by simp) n3263_0_0t9
private theorem n3263_0_0j4 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3263_valid endpointValue3264_valid endpointPass3263_4
private theorem n3263_0_0j10 : SpanFeatureComponent (atomOwner ⟨3263,by decide⟩) 125 (⟨443672369,707788800,by decide,by decide⟩ : ℚ) (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3263_valid endpointValue3264_valid endpointPass3263_10
theorem atomReplay3263 : Numerics.SpanFeatureBounds (atomOwner ⟨3263,by decide⟩) (atomSpan ⟨3263,by decide⟩) (atomLeft ⟨3263,by decide⟩) (atomRight ⟨3263,by decide⟩) := by
  have hs : atomSpan ⟨3263,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3263,by decide⟩ = (⟨443672369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3263,by decide⟩ = (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3263_0_0j0
  · exact n3263_0_0j1
  · exact n3263_0_0j2
  · exact n3263_0_0j3
  · exact n3263_0_0j4
  · exact n3263_0_0j5
  · exact n3263_0_0j6
  · exact n3263_0_0j7
  · exact n3263_0_0j8
  · exact n3263_0_0j9
  · exact n3263_0_0j10

theorem replayPart101 : CoversIndices AtomReplayed 3232 3264 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3232 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3232
  · intro h
    exact atomReplay3233
  · intro h
    exact atomReplay3234
  · intro h
    exact atomReplay3235
  · intro h
    exact atomReplay3236
  · intro h
    exact atomReplay3237
  · intro h
    exact atomReplay3238
  · intro h
    exact atomReplay3239
  · intro h
    exact atomReplay3240
  · intro h
    exact atomReplay3241
  · intro h
    exact atomReplay3242
  · intro h
    exact atomReplay3243
  · intro h
    exact atomReplay3244
  · intro h
    exact atomReplay3245
  · intro h
    exact atomReplay3246
  · intro h
    exact atomReplay3247
  · intro h
    exact atomReplay3248
  · intro h
    exact atomReplay3249
  · intro h
    exact atomReplay3250
  · intro h
    exact atomReplay3251
  · intro h
    exact atomReplay3252
  · intro h
    exact atomReplay3253
  · intro h
    exact atomReplay3254
  · intro h
    exact atomReplay3255
  · intro h
    exact atomReplay3256
  · intro h
    exact atomReplay3257
  · intro h
    exact atomReplay3258
  · intro h
    exact atomReplay3259
  · intro h
    exact atomReplay3260
  · intro h
    exact atomReplay3261
  · intro h
    exact atomReplay3262
  · intro h
    exact atomReplay3263
end Frankl.CertificateFeature
