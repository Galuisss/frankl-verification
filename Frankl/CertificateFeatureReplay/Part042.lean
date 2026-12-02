import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part042
import Frankl.CertificateFeatureReplay.Part040
import Frankl.CertificateActiveSets.Part029
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
import Frankl.CertificateDerivativeRegions.Part046
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1344_0_0j0 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t0
private theorem n1344_0_0j1 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t1
private theorem n1344_0_0j2 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t2
private theorem n1344_0_0j3 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t3
private theorem n1344_0_0j5 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t5
private theorem n1344_0_0j6 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1344_0_0v (fun _ => activeSpan118) n1344_0_0t6
private theorem n1344_0_0j7 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t7
private theorem n1344_0_0j8 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t8
private theorem n1344_0_0j9 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1344_0_0v (by simp) n1344_0_0t9
private theorem n1344_0_0j4 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1344_valid endpointValue1345_valid endpointPass1344_4
private theorem n1344_0_0j10 : SpanFeatureComponent (atomOwner ⟨1344,by decide⟩) 118 (⟨1603,2700,by decide,by decide⟩ : ℚ) (⟨3803,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1344_valid endpointValue1345_valid endpointPass1344_10
theorem atomReplay1344 : Numerics.SpanFeatureBounds (atomOwner ⟨1344,by decide⟩) (atomSpan ⟨1344,by decide⟩) (atomLeft ⟨1344,by decide⟩) (atomRight ⟨1344,by decide⟩) := by
  have hs : atomSpan ⟨1344,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1344,by decide⟩ = (⟨1603,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1344,by decide⟩ = (⟨3803,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1344_0_0j0
  · exact n1344_0_0j1
  · exact n1344_0_0j2
  · exact n1344_0_0j3
  · exact n1344_0_0j4
  · exact n1344_0_0j5
  · exact n1344_0_0j6
  · exact n1344_0_0j7
  · exact n1344_0_0j8
  · exact n1344_0_0j9
  · exact n1344_0_0j10
private theorem n1345_0_0j0 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t0
private theorem n1345_0_0j1 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t1
private theorem n1345_0_0j2 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t2
private theorem n1345_0_0j3 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t3
private theorem n1345_0_0j5 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t5
private theorem n1345_0_0j6 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1345_0_0v (fun _ => activeSpan118) n1345_0_0t6
private theorem n1345_0_0j7 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t7
private theorem n1345_0_0j8 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t8
private theorem n1345_0_0j9 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1345_0_0v (by simp) n1345_0_0t9
private theorem n1345_0_0j4 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1345_valid endpointValue1346_valid endpointPass1345_4
private theorem n1345_0_0j10 : SpanFeatureComponent (atomOwner ⟨1345,by decide⟩) 118 (⟨3803,6400,by decide,by decide⟩ : ℚ) (⟨3211,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1345_valid endpointValue1346_valid endpointPass1345_10
theorem atomReplay1345 : Numerics.SpanFeatureBounds (atomOwner ⟨1345,by decide⟩) (atomSpan ⟨1345,by decide⟩) (atomLeft ⟨1345,by decide⟩) (atomRight ⟨1345,by decide⟩) := by
  have hs : atomSpan ⟨1345,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1345,by decide⟩ = (⟨3803,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1345,by decide⟩ = (⟨3211,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1345_0_0j0
  · exact n1345_0_0j1
  · exact n1345_0_0j2
  · exact n1345_0_0j3
  · exact n1345_0_0j4
  · exact n1345_0_0j5
  · exact n1345_0_0j6
  · exact n1345_0_0j7
  · exact n1345_0_0j8
  · exact n1345_0_0j9
  · exact n1345_0_0j10
private theorem n1346_0_0j0 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_0_0v (by simp) n1346_0_0t0
private theorem n1346_0_0j1 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_0_0v (by simp) n1346_0_0t1
private theorem n1346_0_0j2 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_0_0v (by simp) n1346_0_0t2
private theorem n1346_0_0j3 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_0_0v (by simp) n1346_0_0t3
private theorem n1346_0_0j6 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes118) n1346_0_0v (fun _ => activeSpan118) n1346_0_0t6
private theorem n1346_0_0j7 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_0_0v (by simp) n1346_0_0t7
private theorem n1346_0_0j8 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_0_0v (by simp) n1346_0_0t8
private theorem n1346_0_0j9 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_0_0v (by simp) n1346_0_0t9
private theorem n1346_2_0j5 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨30453,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_2_0v (by simp) n1346_2_0t5
private theorem n1346_2_1j5 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨30453,51200,by decide,by decide⟩ : ℚ) (⟨102799,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_2_1v (by simp) n1346_2_1t5
private theorem n1346_1_0j5 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨102799,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1346_2_0j5 n1346_2_1j5
private theorem n1346_1_1j5 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨102799,172800,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1346_1_1v (by simp) n1346_1_1t5
private theorem n1346_0_0j5 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1346_1_0j5 n1346_1_1j5
private theorem n1346_0_0j4 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion125.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1346_valid endpointValue1347_valid endpointPass1346_4
private theorem n1346_0_0j10 : SpanFeatureComponent (atomOwner ⟨1346,by decide⟩) 118 (⟨3211,5400,by decide,by decide⟩ : ℚ) (⟨119,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion373.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1346_valid endpointValue1347_valid endpointPass1346_10
theorem atomReplay1346 : Numerics.SpanFeatureBounds (atomOwner ⟨1346,by decide⟩) (atomSpan ⟨1346,by decide⟩) (atomLeft ⟨1346,by decide⟩) (atomRight ⟨1346,by decide⟩) := by
  have hs : atomSpan ⟨1346,by decide⟩ = 118 := by decide +kernel
  have hl : atomLeft ⟨1346,by decide⟩ = (⟨3211,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1346,by decide⟩ = (⟨119,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1346_0_0j0
  · exact n1346_0_0j1
  · exact n1346_0_0j2
  · exact n1346_0_0j3
  · exact n1346_0_0j4
  · exact n1346_0_0j5
  · exact n1346_0_0j6
  · exact n1346_0_0j7
  · exact n1346_0_0j8
  · exact n1346_0_0j9
  · exact n1346_0_0j10
private theorem n1347_0_0j0 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_0_0v (by simp) n1347_0_0t0
private theorem n1347_0_0j1 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_0_0v (by simp) n1347_0_0t1
private theorem n1347_0_0j2 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_0_0v (by simp) n1347_0_0t2
private theorem n1347_0_0j3 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_0_0v (by simp) n1347_0_0t3
private theorem n1347_0_0j6 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1347_0_0v (fun _ => activeSpan119) n1347_0_0t6
private theorem n1347_0_0j7 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_0_0v (by simp) n1347_0_0t7
private theorem n1347_0_0j8 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_0_0v (by simp) n1347_0_0t8
private theorem n1347_0_0j9 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_0_0v (by simp) n1347_0_0t9
private theorem n1347_1_0j5 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨102833,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_1_0v (by simp) n1347_1_0t5
private theorem n1347_1_1j5 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨102833,172800,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1347_1_1v (by simp) n1347_1_1t5
private theorem n1347_0_0j5 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1347_1_0j5 n1347_1_1j5
private theorem n1347_0_0j4 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1347_valid endpointValue1348_valid endpointPass1347_4
private theorem n1347_0_0j10 : SpanFeatureComponent (atomOwner ⟨1347,by decide⟩) 119 (⟨119,200,by decide,by decide⟩ : ℚ) (⟨643,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1347_valid endpointValue1348_valid endpointPass1347_10
theorem atomReplay1347 : Numerics.SpanFeatureBounds (atomOwner ⟨1347,by decide⟩) (atomSpan ⟨1347,by decide⟩) (atomLeft ⟨1347,by decide⟩) (atomRight ⟨1347,by decide⟩) := by
  have hs : atomSpan ⟨1347,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1347,by decide⟩ = (⟨119,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1347,by decide⟩ = (⟨643,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1347_0_0j0
  · exact n1347_0_0j1
  · exact n1347_0_0j2
  · exact n1347_0_0j3
  · exact n1347_0_0j4
  · exact n1347_0_0j5
  · exact n1347_0_0j6
  · exact n1347_0_0j7
  · exact n1347_0_0j8
  · exact n1347_0_0j9
  · exact n1347_0_0j10
private theorem n1348_0_0j0 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_0_0v (by simp) n1348_0_0t0
private theorem n1348_0_0j1 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_0_0v (by simp) n1348_0_0t1
private theorem n1348_0_0j2 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_0_0v (by simp) n1348_0_0t2
private theorem n1348_0_0j3 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_0_0v (by simp) n1348_0_0t3
private theorem n1348_0_0j6 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1348_0_0v (fun _ => activeSpan119) n1348_0_0t6
private theorem n1348_0_0j7 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_0_0v (by simp) n1348_0_0t7
private theorem n1348_0_0j8 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_0_0v (by simp) n1348_0_0t8
private theorem n1348_0_0j9 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_0_0v (by simp) n1348_0_0t9
private theorem n1348_1_0j5 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨823303,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_1_0v (by simp) n1348_1_0t5
private theorem n1348_1_1j5 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨823303,1382400,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1348_1_1v (by simp) n1348_1_1t5
private theorem n1348_0_0j5 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1348_1_0j5 n1348_1_1j5
private theorem n1348_0_0j4 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1348_valid endpointValue1349_valid endpointPass1348_4
private theorem n1348_0_0j10 : SpanFeatureComponent (atomOwner ⟨1348,by decide⟩) 119 (⟨643,1080,by decide,by decide⟩ : ℚ) (⟨3813,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1348_valid endpointValue1349_valid endpointPass1348_10
theorem atomReplay1348 : Numerics.SpanFeatureBounds (atomOwner ⟨1348,by decide⟩) (atomSpan ⟨1348,by decide⟩) (atomLeft ⟨1348,by decide⟩) (atomRight ⟨1348,by decide⟩) := by
  have hs : atomSpan ⟨1348,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1348,by decide⟩ = (⟨643,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1348,by decide⟩ = (⟨3813,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1348_0_0j0
  · exact n1348_0_0j1
  · exact n1348_0_0j2
  · exact n1348_0_0j3
  · exact n1348_0_0j4
  · exact n1348_0_0j5
  · exact n1348_0_0j6
  · exact n1348_0_0j7
  · exact n1348_0_0j8
  · exact n1348_0_0j9
  · exact n1348_0_0j10
private theorem n1349_0_0j0 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_0_0v (by simp) n1349_0_0t0
private theorem n1349_0_0j1 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_0_0v (by simp) n1349_0_0t1
private theorem n1349_0_0j2 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_0_0v (by simp) n1349_0_0t2
private theorem n1349_0_0j3 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_0_0v (by simp) n1349_0_0t3
private theorem n1349_0_0j6 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1349_0_0v (fun _ => activeSpan119) n1349_0_0t6
private theorem n1349_0_0j7 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_0_0v (by simp) n1349_0_0t7
private theorem n1349_0_0j8 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_0_0v (by simp) n1349_0_0t8
private theorem n1349_0_0j9 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_0_0v (by simp) n1349_0_0t9
private theorem n1349_1_0j5 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨823949,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_1_0v (by simp) n1349_1_0t5
private theorem n1349_1_1j5 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨823949,1382400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1349_1_1v (by simp) n1349_1_1t5
private theorem n1349_0_0j5 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1349_1_0j5 n1349_1_1j5
private theorem n1349_0_0j4 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1349_valid endpointValue1350_valid endpointPass1349_4
private theorem n1349_0_0j10 : SpanFeatureComponent (atomOwner ⟨1349,by decide⟩) 119 (⟨3813,6400,by decide,by decide⟩ : ℚ) (⟨161,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1349_valid endpointValue1350_valid endpointPass1349_10
theorem atomReplay1349 : Numerics.SpanFeatureBounds (atomOwner ⟨1349,by decide⟩) (atomSpan ⟨1349,by decide⟩) (atomLeft ⟨1349,by decide⟩) (atomRight ⟨1349,by decide⟩) := by
  have hs : atomSpan ⟨1349,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1349,by decide⟩ = (⟨3813,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1349,by decide⟩ = (⟨161,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1349_0_0j0
  · exact n1349_0_0j1
  · exact n1349_0_0j2
  · exact n1349_0_0j3
  · exact n1349_0_0j4
  · exact n1349_0_0j5
  · exact n1349_0_0j6
  · exact n1349_0_0j7
  · exact n1349_0_0j8
  · exact n1349_0_0j9
  · exact n1349_0_0j10
private theorem n1350_0_0j0 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_0_0v (by simp) n1350_0_0t0
private theorem n1350_0_0j1 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_0_0v (by simp) n1350_0_0t1
private theorem n1350_0_0j2 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_0_0v (by simp) n1350_0_0t2
private theorem n1350_0_0j3 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_0_0v (by simp) n1350_0_0t3
private theorem n1350_0_0j6 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1350_0_0v (fun _ => activeSpan119) n1350_0_0t6
private theorem n1350_0_0j7 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_0_0v (by simp) n1350_0_0t7
private theorem n1350_0_0j8 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_0_0v (by simp) n1350_0_0t8
private theorem n1350_0_0j9 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_0_0v (by simp) n1350_0_0t9
private theorem n1350_1_0j5 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨6109,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_1_0v (by simp) n1350_1_0t5
private theorem n1350_1_1j5 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨6109,10240,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1350_1_1v (by simp) n1350_1_1t5
private theorem n1350_0_0j5 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1350_1_0j5 n1350_1_1j5
private theorem n1350_0_0j4 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1350_valid endpointValue1351_valid endpointPass1350_4
private theorem n1350_0_0j10 : SpanFeatureComponent (atomOwner ⟨1350,by decide⟩) 119 (⟨161,270,by decide,by decide⟩ : ℚ) (⟨103141,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1350_valid endpointValue1351_valid endpointPass1350_10
theorem atomReplay1350 : Numerics.SpanFeatureBounds (atomOwner ⟨1350,by decide⟩) (atomSpan ⟨1350,by decide⟩) (atomLeft ⟨1350,by decide⟩) (atomRight ⟨1350,by decide⟩) := by
  have hs : atomSpan ⟨1350,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1350,by decide⟩ = (⟨161,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1350,by decide⟩ = (⟨103141,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1350_0_0j0
  · exact n1350_0_0j1
  · exact n1350_0_0j2
  · exact n1350_0_0j3
  · exact n1350_0_0j4
  · exact n1350_0_0j5
  · exact n1350_0_0j6
  · exact n1350_0_0j7
  · exact n1350_0_0j8
  · exact n1350_0_0j9
  · exact n1350_0_0j10
private theorem n1351_0_0j0 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t0
private theorem n1351_0_0j1 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t1
private theorem n1351_0_0j2 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t2
private theorem n1351_0_0j3 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t3
private theorem n1351_0_0j5 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t5
private theorem n1351_0_0j6 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1351_0_0v (fun _ => activeSpan119) n1351_0_0t6
private theorem n1351_0_0j7 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t7
private theorem n1351_0_0j8 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t8
private theorem n1351_0_0j9 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1351_0_0v (by simp) n1351_0_0t9
private theorem n1351_0_0j4 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1351_valid endpointValue1352_valid endpointPass1351_4
private theorem n1351_0_0j10 : SpanFeatureComponent (atomOwner ⟨1351,by decide⟩) 119 (⟨103141,172800,by decide,by decide⟩ : ℚ) (⟨825553,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1351_valid endpointValue1352_valid endpointPass1351_10
theorem atomReplay1351 : Numerics.SpanFeatureBounds (atomOwner ⟨1351,by decide⟩) (atomSpan ⟨1351,by decide⟩) (atomLeft ⟨1351,by decide⟩) (atomRight ⟨1351,by decide⟩) := by
  have hs : atomSpan ⟨1351,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1351,by decide⟩ = (⟨103141,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1351,by decide⟩ = (⟨825553,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1351_0_0j0
  · exact n1351_0_0j1
  · exact n1351_0_0j2
  · exact n1351_0_0j3
  · exact n1351_0_0j4
  · exact n1351_0_0j5
  · exact n1351_0_0j6
  · exact n1351_0_0j7
  · exact n1351_0_0j8
  · exact n1351_0_0j9
  · exact n1351_0_0j10
private theorem n1352_0_0j0 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t0
private theorem n1352_0_0j1 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t1
private theorem n1352_0_0j2 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t2
private theorem n1352_0_0j3 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t3
private theorem n1352_0_0j5 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t5
private theorem n1352_0_0j6 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1352_0_0v (fun _ => activeSpan119) n1352_0_0t6
private theorem n1352_0_0j7 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t7
private theorem n1352_0_0j8 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t8
private theorem n1352_0_0j9 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1352_0_0v (by simp) n1352_0_0t9
private theorem n1352_0_0j4 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1352_valid endpointValue1353_valid endpointPass1352_4
private theorem n1352_0_0j10 : SpanFeatureComponent (atomOwner ⟨1352,by decide⟩) 119 (⟨825553,1382400,by decide,by decide⟩ : ℚ) (⟨239,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1352_valid endpointValue1353_valid endpointPass1352_10
theorem atomReplay1352 : Numerics.SpanFeatureBounds (atomOwner ⟨1352,by decide⟩) (atomSpan ⟨1352,by decide⟩) (atomLeft ⟨1352,by decide⟩) (atomRight ⟨1352,by decide⟩) := by
  have hs : atomSpan ⟨1352,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1352,by decide⟩ = (⟨825553,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1352,by decide⟩ = (⟨239,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1352_0_0j0
  · exact n1352_0_0j1
  · exact n1352_0_0j2
  · exact n1352_0_0j3
  · exact n1352_0_0j4
  · exact n1352_0_0j5
  · exact n1352_0_0j6
  · exact n1352_0_0j7
  · exact n1352_0_0j8
  · exact n1352_0_0j9
  · exact n1352_0_0j10
private theorem n1353_0_0j0 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_0_0v (by simp) n1353_0_0t0
private theorem n1353_0_0j1 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_0_0v (by simp) n1353_0_0t1
private theorem n1353_0_0j2 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_0_0v (by simp) n1353_0_0t2
private theorem n1353_0_0j3 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_0_0v (by simp) n1353_0_0t3
private theorem n1353_0_0j6 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1353_0_0v (fun _ => activeSpan119) n1353_0_0t6
private theorem n1353_0_0j7 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_0_0v (by simp) n1353_0_0t7
private theorem n1353_0_0j8 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_0_0v (by simp) n1353_0_0t8
private theorem n1353_0_0j9 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_0_0v (by simp) n1353_0_0t9
private theorem n1353_1_0j5 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨6609599,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_1_0v (by simp) n1353_1_0t5
private theorem n1353_1_1j5 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨6609599,11059200,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1353_1_1v (by simp) n1353_1_1t5
private theorem n1353_0_0j5 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1353_1_0j5 n1353_1_1j5
private theorem n1353_0_0j4 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1353_valid endpointValue1354_valid endpointPass1353_4
private theorem n1353_0_0j10 : SpanFeatureComponent (atomOwner ⟨1353,by decide⟩) 119 (⟨239,400,by decide,by decide⟩ : ℚ) (⟨165283,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1353_valid endpointValue1354_valid endpointPass1353_10
theorem atomReplay1353 : Numerics.SpanFeatureBounds (atomOwner ⟨1353,by decide⟩) (atomSpan ⟨1353,by decide⟩) (atomLeft ⟨1353,by decide⟩) (atomRight ⟨1353,by decide⟩) := by
  have hs : atomSpan ⟨1353,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1353,by decide⟩ = (⟨239,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1353,by decide⟩ = (⟨165283,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1353_0_0j0
  · exact n1353_0_0j1
  · exact n1353_0_0j2
  · exact n1353_0_0j3
  · exact n1353_0_0j4
  · exact n1353_0_0j5
  · exact n1353_0_0j6
  · exact n1353_0_0j7
  · exact n1353_0_0j8
  · exact n1353_0_0j9
  · exact n1353_0_0j10
private theorem n1354_0_0j0 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_0_0v (by simp) n1354_0_0t0
private theorem n1354_0_0j1 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_0_0v (by simp) n1354_0_0t1
private theorem n1354_0_0j2 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_0_0v (by simp) n1354_0_0t2
private theorem n1354_0_0j3 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_0_0v (by simp) n1354_0_0t3
private theorem n1354_0_0j6 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1354_0_0v (fun _ => activeSpan119) n1354_0_0t6
private theorem n1354_0_0j7 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_0_0v (by simp) n1354_0_0t7
private theorem n1354_0_0j8 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_0_0v (by simp) n1354_0_0t8
private theorem n1354_0_0j9 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_0_0v (by simp) n1354_0_0t9
private theorem n1354_1_0j5 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨244927,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_1_0v (by simp) n1354_1_0t5
private theorem n1354_1_1j5 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨244927,409600,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1354_1_1v (by simp) n1354_1_1t5
private theorem n1354_0_0j5 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1354_1_0j5 n1354_1_1j5
private theorem n1354_0_0j4 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1354_valid endpointValue1355_valid endpointPass1354_4
private theorem n1354_0_0j10 : SpanFeatureComponent (atomOwner ⟨1354,by decide⟩) 119 (⟨165283,276480,by decide,by decide⟩ : ℚ) (⟨20671,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1354_valid endpointValue1355_valid endpointPass1354_10
theorem atomReplay1354 : Numerics.SpanFeatureBounds (atomOwner ⟨1354,by decide⟩) (atomSpan ⟨1354,by decide⟩) (atomLeft ⟨1354,by decide⟩) (atomRight ⟨1354,by decide⟩) := by
  have hs : atomSpan ⟨1354,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1354,by decide⟩ = (⟨165283,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1354,by decide⟩ = (⟨20671,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1354_0_0j0
  · exact n1354_0_0j1
  · exact n1354_0_0j2
  · exact n1354_0_0j3
  · exact n1354_0_0j4
  · exact n1354_0_0j5
  · exact n1354_0_0j6
  · exact n1354_0_0j7
  · exact n1354_0_0j8
  · exact n1354_0_0j9
  · exact n1354_0_0j10
private theorem n1355_0_0j0 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t0
private theorem n1355_0_0j1 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t1
private theorem n1355_0_0j2 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t2
private theorem n1355_0_0j3 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t3
private theorem n1355_0_0j5 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t5
private theorem n1355_0_0j6 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1355_0_0v (fun _ => activeSpan119) n1355_0_0t6
private theorem n1355_0_0j7 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t7
private theorem n1355_0_0j8 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t8
private theorem n1355_0_0j9 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1355_0_0v (by simp) n1355_0_0t9
private theorem n1355_0_0j4 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1355_valid endpointValue1356_valid endpointPass1355_4
private theorem n1355_0_0j10 : SpanFeatureComponent (atomOwner ⟨1355,by decide⟩) 119 (⟨20671,34560,by decide,by decide⟩ : ℚ) (⟨30639,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1355_valid endpointValue1356_valid endpointPass1355_10
theorem atomReplay1355 : Numerics.SpanFeatureBounds (atomOwner ⟨1355,by decide⟩) (atomSpan ⟨1355,by decide⟩) (atomLeft ⟨1355,by decide⟩) (atomRight ⟨1355,by decide⟩) := by
  have hs : atomSpan ⟨1355,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1355,by decide⟩ = (⟨20671,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1355,by decide⟩ = (⟨30639,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1355_0_0j0
  · exact n1355_0_0j1
  · exact n1355_0_0j2
  · exact n1355_0_0j3
  · exact n1355_0_0j4
  · exact n1355_0_0j5
  · exact n1355_0_0j6
  · exact n1355_0_0j7
  · exact n1355_0_0j8
  · exact n1355_0_0j9
  · exact n1355_0_0j10
private theorem n1356_0_0j0 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t0
private theorem n1356_0_0j1 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t1
private theorem n1356_0_0j2 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t2
private theorem n1356_0_0j3 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t3
private theorem n1356_0_0j5 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t5
private theorem n1356_0_0j6 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1356_0_0v (fun _ => activeSpan119) n1356_0_0t6
private theorem n1356_0_0j7 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t7
private theorem n1356_0_0j8 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t8
private theorem n1356_0_0j9 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1356_0_0v (by simp) n1356_0_0t9
private theorem n1356_0_0j4 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1356_valid endpointValue1357_valid endpointPass1356_4
private theorem n1356_0_0j10 : SpanFeatureComponent (atomOwner ⟨1356,by decide⟩) 119 (⟨30639,51200,by decide,by decide⟩ : ℚ) (⟨3233,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1356_valid endpointValue1357_valid endpointPass1356_10
theorem atomReplay1356 : Numerics.SpanFeatureBounds (atomOwner ⟨1356,by decide⟩) (atomSpan ⟨1356,by decide⟩) (atomLeft ⟨1356,by decide⟩) (atomRight ⟨1356,by decide⟩) := by
  have hs : atomSpan ⟨1356,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1356,by decide⟩ = (⟨30639,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1356,by decide⟩ = (⟨3233,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1356_0_0j0
  · exact n1356_0_0j1
  · exact n1356_0_0j2
  · exact n1356_0_0j3
  · exact n1356_0_0j4
  · exact n1356_0_0j5
  · exact n1356_0_0j6
  · exact n1356_0_0j7
  · exact n1356_0_0j8
  · exact n1356_0_0j9
  · exact n1356_0_0j10
private theorem n1357_0_0j0 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t0
private theorem n1357_0_0j1 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t1
private theorem n1357_0_0j2 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t2
private theorem n1357_0_0j3 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t3
private theorem n1357_0_0j5 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t5
private theorem n1357_0_0j6 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1357_0_0v (fun _ => activeSpan119) n1357_0_0t6
private theorem n1357_0_0j7 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t7
private theorem n1357_0_0j8 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t8
private theorem n1357_0_0j9 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1357_0_0v (by simp) n1357_0_0t9
private theorem n1357_0_0j4 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1357_valid endpointValue1358_valid endpointPass1357_4
private theorem n1357_0_0j10 : SpanFeatureComponent (atomOwner ⟨1357,by decide⟩) 119 (⟨3233,5400,by decide,by decide⟩ : ℚ) (⟨828019,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1357_valid endpointValue1358_valid endpointPass1357_10
theorem atomReplay1357 : Numerics.SpanFeatureBounds (atomOwner ⟨1357,by decide⟩) (atomSpan ⟨1357,by decide⟩) (atomLeft ⟨1357,by decide⟩) (atomRight ⟨1357,by decide⟩) := by
  have hs : atomSpan ⟨1357,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1357,by decide⟩ = (⟨3233,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1357,by decide⟩ = (⟨828019,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1357_0_0j0
  · exact n1357_0_0j1
  · exact n1357_0_0j2
  · exact n1357_0_0j3
  · exact n1357_0_0j4
  · exact n1357_0_0j5
  · exact n1357_0_0j6
  · exact n1357_0_0j7
  · exact n1357_0_0j8
  · exact n1357_0_0j9
  · exact n1357_0_0j10
private theorem n1358_0_0j0 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t0
private theorem n1358_0_0j1 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t1
private theorem n1358_0_0j2 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t2
private theorem n1358_0_0j3 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t3
private theorem n1358_0_0j5 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t5
private theorem n1358_0_0j6 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1358_0_0v (fun _ => activeSpan119) n1358_0_0t6
private theorem n1358_0_0j7 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t7
private theorem n1358_0_0j8 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t8
private theorem n1358_0_0j9 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1358_0_0v (by simp) n1358_0_0t9
private theorem n1358_0_0j4 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1358_valid endpointValue1359_valid endpointPass1358_4
private theorem n1358_0_0j10 : SpanFeatureComponent (atomOwner ⟨1358,by decide⟩) 119 (⟨828019,1382400,by decide,by decide⟩ : ℚ) (⟨767,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1358_valid endpointValue1359_valid endpointPass1358_10
theorem atomReplay1358 : Numerics.SpanFeatureBounds (atomOwner ⟨1358,by decide⟩) (atomSpan ⟨1358,by decide⟩) (atomLeft ⟨1358,by decide⟩) (atomRight ⟨1358,by decide⟩) := by
  have hs : atomSpan ⟨1358,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1358,by decide⟩ = (⟨828019,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1358,by decide⟩ = (⟨767,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1358_0_0j0
  · exact n1358_0_0j1
  · exact n1358_0_0j2
  · exact n1358_0_0j3
  · exact n1358_0_0j4
  · exact n1358_0_0j5
  · exact n1358_0_0j6
  · exact n1358_0_0j7
  · exact n1358_0_0j8
  · exact n1358_0_0j9
  · exact n1358_0_0j10
private theorem n1359_0_0j0 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_0_0v (by simp) n1359_0_0t0
private theorem n1359_0_0j1 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_0_0v (by simp) n1359_0_0t1
private theorem n1359_0_0j2 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_0_0v (by simp) n1359_0_0t2
private theorem n1359_0_0j3 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_0_0v (by simp) n1359_0_0t3
private theorem n1359_0_0j6 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1359_0_0v (fun _ => activeSpan119) n1359_0_0t6
private theorem n1359_0_0j7 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_0_0v (by simp) n1359_0_0t7
private theorem n1359_0_0j8 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_0_0v (by simp) n1359_0_0t8
private theorem n1359_0_0j9 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_0_0v (by simp) n1359_0_0t9
private theorem n1359_2_0j5 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨6628139,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_2_0v (by simp) n1359_2_0t5
private theorem n1359_2_1j5 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨6628139,11059200,by decide,by decide⟩ : ℚ) (⟨165733,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_2_1v (by simp) n1359_2_1t5
private theorem n1359_1_0j5 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨165733,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1359_2_0j5 n1359_2_1j5
private theorem n1359_1_1j5 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨165733,276480,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1359_1_1v (by simp) n1359_1_1t5
private theorem n1359_0_0j5 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1359_1_0j5 n1359_1_1j5
private theorem n1359_0_0j4 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1359_valid endpointValue1360_valid endpointPass1359_4
private theorem n1359_0_0j10 : SpanFeatureComponent (atomOwner ⟨1359,by decide⟩) 119 (⟨767,1280,by decide,by decide⟩ : ℚ) (⟨1619,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1359_valid endpointValue1360_valid endpointPass1359_10
theorem atomReplay1359 : Numerics.SpanFeatureBounds (atomOwner ⟨1359,by decide⟩) (atomSpan ⟨1359,by decide⟩) (atomLeft ⟨1359,by decide⟩) (atomRight ⟨1359,by decide⟩) := by
  have hs : atomSpan ⟨1359,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1359,by decide⟩ = (⟨767,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1359,by decide⟩ = (⟨1619,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1359_0_0j0
  · exact n1359_0_0j1
  · exact n1359_0_0j2
  · exact n1359_0_0j3
  · exact n1359_0_0j4
  · exact n1359_0_0j5
  · exact n1359_0_0j6
  · exact n1359_0_0j7
  · exact n1359_0_0j8
  · exact n1359_0_0j9
  · exact n1359_0_0j10
private theorem n1360_0_0j0 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_0_0v (by simp) n1360_0_0t0
private theorem n1360_0_0j1 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_0_0v (by simp) n1360_0_0t1
private theorem n1360_0_0j2 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_0_0v (by simp) n1360_0_0t2
private theorem n1360_0_0j3 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_0_0v (by simp) n1360_0_0t3
private theorem n1360_0_0j6 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes119) n1360_0_0v (fun _ => activeSpan119) n1360_0_0t6
private theorem n1360_0_0j7 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_0_0v (by simp) n1360_0_0t7
private theorem n1360_0_0j8 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_0_0v (by simp) n1360_0_0t8
private theorem n1360_0_0j9 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_0_0v (by simp) n1360_0_0t9
private theorem n1360_3_0j5 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨1326467,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_3_0v (by simp) n1360_3_0t5
private theorem n1360_3_1j5 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1326467,2211840,by decide,by decide⟩ : ℚ) (⟨30709,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_3_1v (by simp) n1360_3_1t5
private theorem n1360_2_0j5 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨30709,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1360_3_0j5 n1360_3_1j5
private theorem n1360_2_1j5 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨30709,51200,by decide,by decide⟩ : ℚ) (⟨103663,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_2_1v (by simp) n1360_2_1t5
private theorem n1360_1_0j5 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨103663,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1360_2_0j5 n1360_2_1j5
private theorem n1360_1_1j5 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨103663,172800,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1360_1_1v (by simp) n1360_1_1t5
private theorem n1360_0_0j5 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1360_1_0j5 n1360_1_1j5
private theorem n1360_0_0j4 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion126.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1360_valid endpointValue1361_valid endpointPass1360_4
private theorem n1360_0_0j10 : SpanFeatureComponent (atomOwner ⟨1360,by decide⟩) 119 (⟨1619,2700,by decide,by decide⟩ : ℚ) (⟨3,5,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion374.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1360_valid endpointValue1361_valid endpointPass1360_10
theorem atomReplay1360 : Numerics.SpanFeatureBounds (atomOwner ⟨1360,by decide⟩) (atomSpan ⟨1360,by decide⟩) (atomLeft ⟨1360,by decide⟩) (atomRight ⟨1360,by decide⟩) := by
  have hs : atomSpan ⟨1360,by decide⟩ = 119 := by decide +kernel
  have hl : atomLeft ⟨1360,by decide⟩ = (⟨1619,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1360,by decide⟩ = (⟨3,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1360_0_0j0
  · exact n1360_0_0j1
  · exact n1360_0_0j2
  · exact n1360_0_0j3
  · exact n1360_0_0j4
  · exact n1360_0_0j5
  · exact n1360_0_0j6
  · exact n1360_0_0j7
  · exact n1360_0_0j8
  · exact n1360_0_0j9
  · exact n1360_0_0j10
private theorem n1361_0_0j0 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t0
private theorem n1361_0_0j1 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t1
private theorem n1361_0_0j2 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t2
private theorem n1361_0_0j3 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t3
private theorem n1361_0_0j5 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t5
private theorem n1361_0_0j6 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1361_0_0v (fun _ => activeSpan120) n1361_0_0t6
private theorem n1361_0_0j7 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t7
private theorem n1361_0_0j8 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t8
private theorem n1361_0_0j9 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1361_0_0v (by simp) n1361_0_0t9
private theorem n1361_0_0j4 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1361_valid endpointValue1362_valid endpointPass1361_4
private theorem n1361_0_0j10 : SpanFeatureComponent (atomOwner ⟨1361,by decide⟩) 120 (⟨3,5,by decide,by decide⟩ : ℚ) (⟨1621,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1361_valid endpointValue1362_valid endpointPass1361_10
theorem atomReplay1361 : Numerics.SpanFeatureBounds (atomOwner ⟨1361,by decide⟩) (atomSpan ⟨1361,by decide⟩) (atomLeft ⟨1361,by decide⟩) (atomRight ⟨1361,by decide⟩) := by
  have hs : atomSpan ⟨1361,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1361,by decide⟩ = (⟨3,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1361,by decide⟩ = (⟨1621,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1361_0_0j0
  · exact n1361_0_0j1
  · exact n1361_0_0j2
  · exact n1361_0_0j3
  · exact n1361_0_0j4
  · exact n1361_0_0j5
  · exact n1361_0_0j6
  · exact n1361_0_0j7
  · exact n1361_0_0j8
  · exact n1361_0_0j9
  · exact n1361_0_0j10
private theorem n1362_0_0j0 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t0
private theorem n1362_0_0j1 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t1
private theorem n1362_0_0j2 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t2
private theorem n1362_0_0j3 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t3
private theorem n1362_0_0j5 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t5
private theorem n1362_0_0j6 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1362_0_0v (fun _ => activeSpan120) n1362_0_0t6
private theorem n1362_0_0j7 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t7
private theorem n1362_0_0j8 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t8
private theorem n1362_0_0j9 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1362_0_0v (by simp) n1362_0_0t9
private theorem n1362_0_0j4 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1362_valid endpointValue1363_valid endpointPass1362_4
private theorem n1362_0_0j10 : SpanFeatureComponent (atomOwner ⟨1362,by decide⟩) 120 (⟨1621,2700,by decide,by decide⟩ : ℚ) (⟨166043,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1362_valid endpointValue1363_valid endpointPass1362_10
theorem atomReplay1362 : Numerics.SpanFeatureBounds (atomOwner ⟨1362,by decide⟩) (atomSpan ⟨1362,by decide⟩) (atomLeft ⟨1362,by decide⟩) (atomRight ⟨1362,by decide⟩) := by
  have hs : atomSpan ⟨1362,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1362,by decide⟩ = (⟨1621,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1362,by decide⟩ = (⟨166043,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1362_0_0j0
  · exact n1362_0_0j1
  · exact n1362_0_0j2
  · exact n1362_0_0j3
  · exact n1362_0_0j4
  · exact n1362_0_0j5
  · exact n1362_0_0j6
  · exact n1362_0_0j7
  · exact n1362_0_0j8
  · exact n1362_0_0j9
  · exact n1362_0_0j10
private theorem n1363_0_0j0 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t0
private theorem n1363_0_0j1 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t1
private theorem n1363_0_0j2 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t2
private theorem n1363_0_0j3 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t3
private theorem n1363_0_0j5 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t5
private theorem n1363_0_0j6 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1363_0_0v (fun _ => activeSpan120) n1363_0_0t6
private theorem n1363_0_0j7 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t7
private theorem n1363_0_0j8 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t8
private theorem n1363_0_0j9 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1363_0_0v (by simp) n1363_0_0t9
private theorem n1363_0_0j4 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1363_valid endpointValue1364_valid endpointPass1363_4
private theorem n1363_0_0j10 : SpanFeatureComponent (atomOwner ⟨1363,by decide⟩) 120 (⟨166043,276480,by decide,by decide⟩ : ℚ) (⟨769,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1363_valid endpointValue1364_valid endpointPass1363_10
theorem atomReplay1363 : Numerics.SpanFeatureBounds (atomOwner ⟨1363,by decide⟩) (atomSpan ⟨1363,by decide⟩) (atomLeft ⟨1363,by decide⟩) (atomRight ⟨1363,by decide⟩) := by
  have hs : atomSpan ⟨1363,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1363,by decide⟩ = (⟨166043,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1363,by decide⟩ = (⟨769,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1363_0_0j0
  · exact n1363_0_0j1
  · exact n1363_0_0j2
  · exact n1363_0_0j3
  · exact n1363_0_0j4
  · exact n1363_0_0j5
  · exact n1363_0_0j6
  · exact n1363_0_0j7
  · exact n1363_0_0j8
  · exact n1363_0_0j9
  · exact n1363_0_0j10
private theorem n1364_0_0j0 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t0
private theorem n1364_0_0j1 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t1
private theorem n1364_0_0j2 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t2
private theorem n1364_0_0j3 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t3
private theorem n1364_0_0j5 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t5
private theorem n1364_0_0j6 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1364_0_0v (fun _ => activeSpan120) n1364_0_0t6
private theorem n1364_0_0j7 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t7
private theorem n1364_0_0j8 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t8
private theorem n1364_0_0j9 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1364_0_0v (by simp) n1364_0_0t9
private theorem n1364_0_0j4 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1364_valid endpointValue1365_valid endpointPass1364_4
private theorem n1364_0_0j10 : SpanFeatureComponent (atomOwner ⟨1364,by decide⟩) 120 (⟨769,1280,by decide,by decide⟩ : ℚ) (⟨830861,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1364_valid endpointValue1365_valid endpointPass1364_10
theorem atomReplay1364 : Numerics.SpanFeatureBounds (atomOwner ⟨1364,by decide⟩) (atomSpan ⟨1364,by decide⟩) (atomLeft ⟨1364,by decide⟩) (atomRight ⟨1364,by decide⟩) := by
  have hs : atomSpan ⟨1364,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1364,by decide⟩ = (⟨769,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1364,by decide⟩ = (⟨830861,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1364_0_0j0
  · exact n1364_0_0j1
  · exact n1364_0_0j2
  · exact n1364_0_0j3
  · exact n1364_0_0j4
  · exact n1364_0_0j5
  · exact n1364_0_0j6
  · exact n1364_0_0j7
  · exact n1364_0_0j8
  · exact n1364_0_0j9
  · exact n1364_0_0j10
private theorem n1365_0_0j0 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t0
private theorem n1365_0_0j1 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t1
private theorem n1365_0_0j2 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t2
private theorem n1365_0_0j3 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t3
private theorem n1365_0_0j5 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t5
private theorem n1365_0_0j6 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1365_0_0v (fun _ => activeSpan120) n1365_0_0t6
private theorem n1365_0_0j7 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t7
private theorem n1365_0_0j8 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t8
private theorem n1365_0_0j9 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1365_0_0v (by simp) n1365_0_0t9
private theorem n1365_0_0j4 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1365_valid endpointValue1366_valid endpointPass1365_4
private theorem n1365_0_0j10 : SpanFeatureComponent (atomOwner ⟨1365,by decide⟩) 120 (⟨830861,1382400,by decide,by decide⟩ : ℚ) (⟨3247,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1365_valid endpointValue1366_valid endpointPass1365_10
theorem atomReplay1365 : Numerics.SpanFeatureBounds (atomOwner ⟨1365,by decide⟩) (atomSpan ⟨1365,by decide⟩) (atomLeft ⟨1365,by decide⟩) (atomRight ⟨1365,by decide⟩) := by
  have hs : atomSpan ⟨1365,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1365,by decide⟩ = (⟨830861,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1365,by decide⟩ = (⟨3247,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1365_0_0j0
  · exact n1365_0_0j1
  · exact n1365_0_0j2
  · exact n1365_0_0j3
  · exact n1365_0_0j4
  · exact n1365_0_0j5
  · exact n1365_0_0j6
  · exact n1365_0_0j7
  · exact n1365_0_0j8
  · exact n1365_0_0j9
  · exact n1365_0_0j10
private theorem n1366_0_0j0 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t0
private theorem n1366_0_0j1 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t1
private theorem n1366_0_0j2 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t2
private theorem n1366_0_0j3 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t3
private theorem n1366_0_0j5 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t5
private theorem n1366_0_0j6 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1366_0_0v (fun _ => activeSpan120) n1366_0_0t6
private theorem n1366_0_0j7 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t7
private theorem n1366_0_0j8 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t8
private theorem n1366_0_0j9 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1366_0_0v (by simp) n1366_0_0t9
private theorem n1366_0_0j4 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1366_valid endpointValue1367_valid endpointPass1366_4
private theorem n1366_0_0j10 : SpanFeatureComponent (atomOwner ⟨1366,by decide⟩) 120 (⟨3247,5400,by decide,by decide⟩ : ℚ) (⟨30801,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1366_valid endpointValue1367_valid endpointPass1366_10
theorem atomReplay1366 : Numerics.SpanFeatureBounds (atomOwner ⟨1366,by decide⟩) (atomSpan ⟨1366,by decide⟩) (atomLeft ⟨1366,by decide⟩) (atomRight ⟨1366,by decide⟩) := by
  have hs : atomSpan ⟨1366,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1366,by decide⟩ = (⟨3247,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1366,by decide⟩ = (⟨30801,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1366_0_0j0
  · exact n1366_0_0j1
  · exact n1366_0_0j2
  · exact n1366_0_0j3
  · exact n1366_0_0j4
  · exact n1366_0_0j5
  · exact n1366_0_0j6
  · exact n1366_0_0j7
  · exact n1366_0_0j8
  · exact n1366_0_0j9
  · exact n1366_0_0j10
private theorem n1367_0_0j0 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t0
private theorem n1367_0_0j1 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t1
private theorem n1367_0_0j2 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t2
private theorem n1367_0_0j3 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t3
private theorem n1367_0_0j5 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t5
private theorem n1367_0_0j6 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1367_0_0v (fun _ => activeSpan120) n1367_0_0t6
private theorem n1367_0_0j7 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t7
private theorem n1367_0_0j8 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t8
private theorem n1367_0_0j9 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1367_0_0v (by simp) n1367_0_0t9
private theorem n1367_0_0j4 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1367_valid endpointValue1368_valid endpointPass1367_4
private theorem n1367_0_0j10 : SpanFeatureComponent (atomOwner ⟨1367,by decide⟩) 120 (⟨30801,51200,by decide,by decide⟩ : ℚ) (⟨20801,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1367_valid endpointValue1368_valid endpointPass1367_10
theorem atomReplay1367 : Numerics.SpanFeatureBounds (atomOwner ⟨1367,by decide⟩) (atomSpan ⟨1367,by decide⟩) (atomLeft ⟨1367,by decide⟩) (atomRight ⟨1367,by decide⟩) := by
  have hs : atomSpan ⟨1367,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1367,by decide⟩ = (⟨30801,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1367,by decide⟩ = (⟨20801,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1367_0_0j0
  · exact n1367_0_0j1
  · exact n1367_0_0j2
  · exact n1367_0_0j3
  · exact n1367_0_0j4
  · exact n1367_0_0j5
  · exact n1367_0_0j6
  · exact n1367_0_0j7
  · exact n1367_0_0j8
  · exact n1367_0_0j9
  · exact n1367_0_0j10
private theorem n1368_0_0j0 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t0
private theorem n1368_0_0j1 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t1
private theorem n1368_0_0j2 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t2
private theorem n1368_0_0j3 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t3
private theorem n1368_0_0j5 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t5
private theorem n1368_0_0j6 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1368_0_0v (fun _ => activeSpan120) n1368_0_0t6
private theorem n1368_0_0j7 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t7
private theorem n1368_0_0j8 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t8
private theorem n1368_0_0j9 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1368_0_0v (by simp) n1368_0_0t9
private theorem n1368_0_0j4 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1368_valid endpointValue1369_valid endpointPass1368_4
private theorem n1368_0_0j10 : SpanFeatureComponent (atomOwner ⟨1368,by decide⟩) 120 (⟨20801,34560,by decide,by decide⟩ : ℚ) (⟨166493,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1368_valid endpointValue1369_valid endpointPass1368_10
theorem atomReplay1368 : Numerics.SpanFeatureBounds (atomOwner ⟨1368,by decide⟩) (atomSpan ⟨1368,by decide⟩) (atomLeft ⟨1368,by decide⟩) (atomRight ⟨1368,by decide⟩) := by
  have hs : atomSpan ⟨1368,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1368,by decide⟩ = (⟨20801,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1368,by decide⟩ = (⟨166493,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1368_0_0j0
  · exact n1368_0_0j1
  · exact n1368_0_0j2
  · exact n1368_0_0j3
  · exact n1368_0_0j4
  · exact n1368_0_0j5
  · exact n1368_0_0j6
  · exact n1368_0_0j7
  · exact n1368_0_0j8
  · exact n1368_0_0j9
  · exact n1368_0_0j10
private theorem n1369_0_0j0 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t0
private theorem n1369_0_0j1 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t1
private theorem n1369_0_0j2 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t2
private theorem n1369_0_0j3 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t3
private theorem n1369_0_0j5 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t5
private theorem n1369_0_0j6 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1369_0_0v (fun _ => activeSpan120) n1369_0_0t6
private theorem n1369_0_0j7 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t7
private theorem n1369_0_0j8 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t8
private theorem n1369_0_0j9 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1369_0_0v (by simp) n1369_0_0t9
private theorem n1369_0_0j4 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1369_valid endpointValue1370_valid endpointPass1369_4
private theorem n1369_0_0j10 : SpanFeatureComponent (atomOwner ⟨1369,by decide⟩) 120 (⟨166493,276480,by decide,by decide⟩ : ℚ) (⟨6661441,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1369_valid endpointValue1370_valid endpointPass1369_10
theorem atomReplay1369 : Numerics.SpanFeatureBounds (atomOwner ⟨1369,by decide⟩) (atomSpan ⟨1369,by decide⟩) (atomLeft ⟨1369,by decide⟩) (atomRight ⟨1369,by decide⟩) := by
  have hs : atomSpan ⟨1369,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1369,by decide⟩ = (⟨166493,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1369,by decide⟩ = (⟨6661441,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1369_0_0j0
  · exact n1369_0_0j1
  · exact n1369_0_0j2
  · exact n1369_0_0j3
  · exact n1369_0_0j4
  · exact n1369_0_0j5
  · exact n1369_0_0j6
  · exact n1369_0_0j7
  · exact n1369_0_0j8
  · exact n1369_0_0j9
  · exact n1369_0_0j10
private theorem n1370_0_0j0 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t0
private theorem n1370_0_0j1 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t1
private theorem n1370_0_0j2 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t2
private theorem n1370_0_0j3 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t3
private theorem n1370_0_0j5 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t5
private theorem n1370_0_0j6 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1370_0_0v (fun _ => activeSpan120) n1370_0_0t6
private theorem n1370_0_0j7 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t7
private theorem n1370_0_0j8 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t8
private theorem n1370_0_0j9 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1370_0_0v (by simp) n1370_0_0t9
private theorem n1370_0_0j4 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1370_valid endpointValue1371_valid endpointPass1370_4
private theorem n1370_0_0j10 : SpanFeatureComponent (atomOwner ⟨1370,by decide⟩) 120 (⟨6661441,11059200,by decide,by decide⟩ : ℚ) (⟨241,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1370_valid endpointValue1371_valid endpointPass1370_10
theorem atomReplay1370 : Numerics.SpanFeatureBounds (atomOwner ⟨1370,by decide⟩) (atomSpan ⟨1370,by decide⟩) (atomLeft ⟨1370,by decide⟩) (atomRight ⟨1370,by decide⟩) := by
  have hs : atomSpan ⟨1370,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1370,by decide⟩ = (⟨6661441,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1370,by decide⟩ = (⟨241,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1370_0_0j0
  · exact n1370_0_0j1
  · exact n1370_0_0j2
  · exact n1370_0_0j3
  · exact n1370_0_0j4
  · exact n1370_0_0j5
  · exact n1370_0_0j6
  · exact n1370_0_0j7
  · exact n1370_0_0j8
  · exact n1370_0_0j9
  · exact n1370_0_0j10
private theorem n1371_0_0j0 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t0
private theorem n1371_0_0j1 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t1
private theorem n1371_0_0j2 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t2
private theorem n1371_0_0j3 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t3
private theorem n1371_0_0j5 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t5
private theorem n1371_0_0j6 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1371_0_0v (fun _ => activeSpan120) n1371_0_0t6
private theorem n1371_0_0j7 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t7
private theorem n1371_0_0j8 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t8
private theorem n1371_0_0j9 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1371_0_0v (by simp) n1371_0_0t9
private theorem n1371_0_0j4 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1371_valid endpointValue1372_valid endpointPass1371_4
private theorem n1371_0_0j10 : SpanFeatureComponent (atomOwner ⟨1371,by decide⟩) 120 (⟨241,400,by decide,by decide⟩ : ℚ) (⟨1332979,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1371_valid endpointValue1372_valid endpointPass1371_10
theorem atomReplay1371 : Numerics.SpanFeatureBounds (atomOwner ⟨1371,by decide⟩) (atomSpan ⟨1371,by decide⟩) (atomLeft ⟨1371,by decide⟩) (atomRight ⟨1371,by decide⟩) := by
  have hs : atomSpan ⟨1371,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1371,by decide⟩ = (⟨241,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1371,by decide⟩ = (⟨1332979,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1371_0_0j0
  · exact n1371_0_0j1
  · exact n1371_0_0j2
  · exact n1371_0_0j3
  · exact n1371_0_0j4
  · exact n1371_0_0j5
  · exact n1371_0_0j6
  · exact n1371_0_0j7
  · exact n1371_0_0j8
  · exact n1371_0_0j9
  · exact n1371_0_0j10
private theorem n1372_0_0j0 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t0
private theorem n1372_0_0j1 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t1
private theorem n1372_0_0j2 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t2
private theorem n1372_0_0j3 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t3
private theorem n1372_0_0j5 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t5
private theorem n1372_0_0j6 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1372_0_0v (fun _ => activeSpan120) n1372_0_0t6
private theorem n1372_0_0j7 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t7
private theorem n1372_0_0j8 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t8
private theorem n1372_0_0j9 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1372_0_0v (by simp) n1372_0_0t9
private theorem n1372_0_0j4 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1372_valid endpointValue1373_valid endpointPass1372_4
private theorem n1372_0_0j10 : SpanFeatureComponent (atomOwner ⟨1372,by decide⟩) 120 (⟨1332979,2211840,by decide,by decide⟩ : ℚ) (⟨833327,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1372_valid endpointValue1373_valid endpointPass1372_10
theorem atomReplay1372 : Numerics.SpanFeatureBounds (atomOwner ⟨1372,by decide⟩) (atomSpan ⟨1372,by decide⟩) (atomLeft ⟨1372,by decide⟩) (atomRight ⟨1372,by decide⟩) := by
  have hs : atomSpan ⟨1372,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1372,by decide⟩ = (⟨1332979,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1372,by decide⟩ = (⟨833327,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1372_0_0j0
  · exact n1372_0_0j1
  · exact n1372_0_0j2
  · exact n1372_0_0j3
  · exact n1372_0_0j4
  · exact n1372_0_0j5
  · exact n1372_0_0j6
  · exact n1372_0_0j7
  · exact n1372_0_0j8
  · exact n1372_0_0j9
  · exact n1372_0_0j10
private theorem n1373_0_0j0 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t0
private theorem n1373_0_0j1 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t1
private theorem n1373_0_0j2 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t2
private theorem n1373_0_0j3 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t3
private theorem n1373_0_0j5 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t5
private theorem n1373_0_0j6 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1373_0_0v (fun _ => activeSpan120) n1373_0_0t6
private theorem n1373_0_0j7 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t7
private theorem n1373_0_0j8 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t8
private theorem n1373_0_0j9 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1373_0_0v (by simp) n1373_0_0t9
private theorem n1373_0_0j4 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1373_valid endpointValue1374_valid endpointPass1373_4
private theorem n1373_0_0j10 : SpanFeatureComponent (atomOwner ⟨1373,by decide⟩) 120 (⟨833327,1382400,by decide,by decide⟩ : ℚ) (⟨9879,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1373_valid endpointValue1374_valid endpointPass1373_10
theorem atomReplay1373 : Numerics.SpanFeatureBounds (atomOwner ⟨1373,by decide⟩) (atomSpan ⟨1373,by decide⟩) (atomLeft ⟨1373,by decide⟩) (atomRight ⟨1373,by decide⟩) := by
  have hs : atomSpan ⟨1373,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1373,by decide⟩ = (⟨833327,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1373,by decide⟩ = (⟨9879,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1373_0_0j0
  · exact n1373_0_0j1
  · exact n1373_0_0j2
  · exact n1373_0_0j3
  · exact n1373_0_0j4
  · exact n1373_0_0j5
  · exact n1373_0_0j6
  · exact n1373_0_0j7
  · exact n1373_0_0j8
  · exact n1373_0_0j9
  · exact n1373_0_0j10
private theorem n1374_0_0j0 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t0
private theorem n1374_0_0j1 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t1
private theorem n1374_0_0j2 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t2
private theorem n1374_0_0j3 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t3
private theorem n1374_0_0j5 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t5
private theorem n1374_0_0j6 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1374_0_0v (fun _ => activeSpan120) n1374_0_0t6
private theorem n1374_0_0j7 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t7
private theorem n1374_0_0j8 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t8
private theorem n1374_0_0j9 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1374_0_0v (by simp) n1374_0_0t9
private theorem n1374_0_0j4 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1374_valid endpointValue1375_valid endpointPass1374_4
private theorem n1374_0_0j10 : SpanFeatureComponent (atomOwner ⟨1374,by decide⟩) 120 (⟨9879,16384,by decide,by decide⟩ : ℚ) (⟨104219,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1374_valid endpointValue1375_valid endpointPass1374_10
theorem atomReplay1374 : Numerics.SpanFeatureBounds (atomOwner ⟨1374,by decide⟩) (atomSpan ⟨1374,by decide⟩) (atomLeft ⟨1374,by decide⟩) (atomRight ⟨1374,by decide⟩) := by
  have hs : atomSpan ⟨1374,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1374,by decide⟩ = (⟨9879,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1374,by decide⟩ = (⟨104219,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1374_0_0j0
  · exact n1374_0_0j1
  · exact n1374_0_0j2
  · exact n1374_0_0j3
  · exact n1374_0_0j4
  · exact n1374_0_0j5
  · exact n1374_0_0j6
  · exact n1374_0_0j7
  · exact n1374_0_0j8
  · exact n1374_0_0j9
  · exact n1374_0_0j10
private theorem n1375_0_0j0 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t0
private theorem n1375_0_0j1 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t1
private theorem n1375_0_0j2 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t2
private theorem n1375_0_0j3 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t3
private theorem n1375_0_0j5 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t5
private theorem n1375_0_0j6 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes120) n1375_0_0v (fun _ => activeSpan120) n1375_0_0t6
private theorem n1375_0_0j7 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t7
private theorem n1375_0_0j8 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t8
private theorem n1375_0_0j9 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1375_0_0v (by simp) n1375_0_0t9
private theorem n1375_0_0j4 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion127.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1375_valid endpointValue1376_valid endpointPass1375_4
private theorem n1375_0_0j10 : SpanFeatureComponent (atomOwner ⟨1375,by decide⟩) 120 (⟨104219,172800,by decide,by decide⟩ : ℚ) (⟨6671683,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion375.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1375_valid endpointValue1376_valid endpointPass1375_10
theorem atomReplay1375 : Numerics.SpanFeatureBounds (atomOwner ⟨1375,by decide⟩) (atomSpan ⟨1375,by decide⟩) (atomLeft ⟨1375,by decide⟩) (atomRight ⟨1375,by decide⟩) := by
  have hs : atomSpan ⟨1375,by decide⟩ = 120 := by decide +kernel
  have hl : atomLeft ⟨1375,by decide⟩ = (⟨104219,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1375,by decide⟩ = (⟨6671683,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1375_0_0j0
  · exact n1375_0_0j1
  · exact n1375_0_0j2
  · exact n1375_0_0j3
  · exact n1375_0_0j4
  · exact n1375_0_0j5
  · exact n1375_0_0j6
  · exact n1375_0_0j7
  · exact n1375_0_0j8
  · exact n1375_0_0j9
  · exact n1375_0_0j10

theorem replayPart42 : CoversIndices AtomReplayed 1344 1376 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1344 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1344
  · intro h
    exact atomReplay1345
  · intro h
    exact atomReplay1346
  · intro h
    exact atomReplay1347
  · intro h
    exact atomReplay1348
  · intro h
    exact atomReplay1349
  · intro h
    exact atomReplay1350
  · intro h
    exact atomReplay1351
  · intro h
    exact atomReplay1352
  · intro h
    exact atomReplay1353
  · intro h
    exact atomReplay1354
  · intro h
    exact atomReplay1355
  · intro h
    exact atomReplay1356
  · intro h
    exact atomReplay1357
  · intro h
    exact atomReplay1358
  · intro h
    exact atomReplay1359
  · intro h
    exact atomReplay1360
  · intro h
    exact atomReplay1361
  · intro h
    exact atomReplay1362
  · intro h
    exact atomReplay1363
  · intro h
    exact atomReplay1364
  · intro h
    exact atomReplay1365
  · intro h
    exact atomReplay1366
  · intro h
    exact atomReplay1367
  · intro h
    exact atomReplay1368
  · intro h
    exact atomReplay1369
  · intro h
    exact atomReplay1370
  · intro h
    exact atomReplay1371
  · intro h
    exact atomReplay1372
  · intro h
    exact atomReplay1373
  · intro h
    exact atomReplay1374
  · intro h
    exact atomReplay1375
end Frankl.CertificateFeature
