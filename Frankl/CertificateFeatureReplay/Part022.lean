import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part022
import Frankl.CertificateFeatureReplay.Part020
import Frankl.CertificateActiveSets.Part004
import Frankl.CertificateActiveSets.Part005
import Frankl.CertificateActiveSets.Part006
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part003
import Frankl.CertificateDerivativeRegions.Part004
import Frankl.CertificateDerivativeRegions.Part030
import Frankl.CertificateDerivativeRegions.Part031
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n704_0_0j0 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_0_0v (by simp) n704_0_0t0
private theorem n704_0_0j1 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_0_0v (by simp) n704_0_0t1
private theorem n704_0_0j2 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_0_0v (by simp) n704_0_0t2
private theorem n704_0_0j3 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_0_0v (by simp) n704_0_0t3
private theorem n704_0_0j7 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_0_0v (by simp) n704_0_0t7
private theorem n704_0_0j8 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_0_0v (by simp) n704_0_0t8
private theorem n704_0_0j9 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_0_0v (by simp) n704_0_0t9
private theorem n704_1_0j5 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨61,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_1_0v (by simp) n704_1_0t5
private theorem n704_1_0j6 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨61,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes18) n704_1_0v (fun _ => activeSpan18) n704_1_0t6
private theorem n704_1_1j6 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨61,675,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes18) n704_1_1v (fun _ => activeSpan18) n704_1_1t6
private theorem n704_2_2j5 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨61,675,by decide,by decide⟩ : ℚ) (⟨581,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_2_2v (by simp) n704_2_2t5
private theorem n704_2_3j5 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨581,6400,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n704_2_3v (by simp) n704_2_3t5
private theorem n704_1_1j5 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨61,675,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n704_2_2j5 n704_2_3j5
private theorem n704_0_0j5 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n704_1_0j5 n704_1_1j5
private theorem n704_0_0j6 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n704_1_0j6 n704_1_1j6
private theorem n704_0_0j4 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion25.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue704_valid endpointValue705_valid endpointPass704_4
private theorem n704_0_0j10 : SpanFeatureComponent (atomOwner ⟨704,by decide⟩) 18 (⟨9,100,by decide,by decide⟩ : ℚ) (⟨493,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion246.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue704_valid endpointValue705_valid endpointPass704_10
theorem atomReplay704 : Numerics.SpanFeatureBounds (atomOwner ⟨704,by decide⟩) (atomSpan ⟨704,by decide⟩) (atomLeft ⟨704,by decide⟩) (atomRight ⟨704,by decide⟩) := by
  have hs : atomSpan ⟨704,by decide⟩ = 18 := by decide +kernel
  have hl : atomLeft ⟨704,by decide⟩ = (⟨9,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨704,by decide⟩ = (⟨493,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n704_0_0j0
  · exact n704_0_0j1
  · exact n704_0_0j2
  · exact n704_0_0j3
  · exact n704_0_0j4
  · exact n704_0_0j5
  · exact n704_0_0j6
  · exact n704_0_0j7
  · exact n704_0_0j8
  · exact n704_0_0j9
  · exact n704_0_0j10
private theorem n705_0_0j0 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_0_0v (by simp) n705_0_0t0
private theorem n705_0_0j1 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_0_0v (by simp) n705_0_0t1
private theorem n705_0_0j2 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_0_0v (by simp) n705_0_0t2
private theorem n705_0_0j3 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_0_0v (by simp) n705_0_0t3
private theorem n705_0_0j6 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes18) n705_0_0v (fun _ => activeSpan18) n705_0_0t6
private theorem n705_0_0j7 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_0_0v (by simp) n705_0_0t7
private theorem n705_0_0j8 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_0_0v (by simp) n705_0_0t8
private theorem n705_0_0j9 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_0_0v (by simp) n705_0_0t9
private theorem n705_1_0j5 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨15877,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_1_0v (by simp) n705_1_0t5
private theorem n705_1_1j5 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨15877,172800,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n705_1_1v (by simp) n705_1_1t5
private theorem n705_0_0j5 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n705_1_0j5 n705_1_1j5
private theorem n705_0_0j4 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion25.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue705_valid endpointValue706_valid endpointPass705_4
private theorem n705_0_0j10 : SpanFeatureComponent (atomOwner ⟨705,by decide⟩) 18 (⟨493,5400,by decide,by decide⟩ : ℚ) (⟨37,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion246.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue705_valid endpointValue706_valid endpointPass705_10
theorem atomReplay705 : Numerics.SpanFeatureBounds (atomOwner ⟨705,by decide⟩) (atomSpan ⟨705,by decide⟩) (atomLeft ⟨705,by decide⟩) (atomRight ⟨705,by decide⟩) := by
  have hs : atomSpan ⟨705,by decide⟩ = 18 := by decide +kernel
  have hl : atomLeft ⟨705,by decide⟩ = (⟨493,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨705,by decide⟩ = (⟨37,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n705_0_0j0
  · exact n705_0_0j1
  · exact n705_0_0j2
  · exact n705_0_0j3
  · exact n705_0_0j4
  · exact n705_0_0j5
  · exact n705_0_0j6
  · exact n705_0_0j7
  · exact n705_0_0j8
  · exact n705_0_0j9
  · exact n705_0_0j10
private theorem n706_0_0j0 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_0_0v (by simp) n706_0_0t0
private theorem n706_0_0j1 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_0_0v (by simp) n706_0_0t1
private theorem n706_0_0j2 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_0_0v (by simp) n706_0_0t2
private theorem n706_0_0j3 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_0_0v (by simp) n706_0_0t3
private theorem n706_0_0j6 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes18) n706_0_0v (fun _ => activeSpan18) n706_0_0t6
private theorem n706_0_0j7 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_0_0v (by simp) n706_0_0t7
private theorem n706_0_0j8 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_0_0v (by simp) n706_0_0t8
private theorem n706_0_0j9 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_0_0v (by simp) n706_0_0t9
private theorem n706_1_0j5 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨16091,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_1_0v (by simp) n706_1_0t5
private theorem n706_1_1j5 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨16091,172800,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n706_1_1v (by simp) n706_1_1t5
private theorem n706_0_0j5 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n706_1_0j5 n706_1_1j5
private theorem n706_0_0j4 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion25.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue706_valid endpointValue707_valid endpointPass706_4
private theorem n706_0_0j10 : SpanFeatureComponent (atomOwner ⟨706,by decide⟩) 18 (⟨37,400,by decide,by decide⟩ : ℚ) (⟨253,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion246.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue706_valid endpointValue707_valid endpointPass706_10
theorem atomReplay706 : Numerics.SpanFeatureBounds (atomOwner ⟨706,by decide⟩) (atomSpan ⟨706,by decide⟩) (atomLeft ⟨706,by decide⟩) (atomRight ⟨706,by decide⟩) := by
  have hs : atomSpan ⟨706,by decide⟩ = 18 := by decide +kernel
  have hl : atomLeft ⟨706,by decide⟩ = (⟨37,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨706,by decide⟩ = (⟨253,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n706_0_0j0
  · exact n706_0_0j1
  · exact n706_0_0j2
  · exact n706_0_0j3
  · exact n706_0_0j4
  · exact n706_0_0j5
  · exact n706_0_0j6
  · exact n706_0_0j7
  · exact n706_0_0j8
  · exact n706_0_0j9
  · exact n706_0_0j10
private theorem n707_0_0j0 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_0_0v (by simp) n707_0_0t0
private theorem n707_0_0j1 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_0_0v (by simp) n707_0_0t1
private theorem n707_0_0j2 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_0_0v (by simp) n707_0_0t2
private theorem n707_0_0j3 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_0_0v (by simp) n707_0_0t3
private theorem n707_0_0j7 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_0_0v (by simp) n707_0_0t7
private theorem n707_0_0j8 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_0_0v (by simp) n707_0_0t8
private theorem n707_0_0j9 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_0_0v (by simp) n707_0_0t9
private theorem n707_1_0j5 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨511,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_1_0v (by simp) n707_1_0t5
private theorem n707_1_0j6 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨511,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes18) n707_1_0v (fun _ => activeSpan18) n707_1_0t6
private theorem n707_2_2j5 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨511,5400,by decide,by decide⟩ : ℚ) (⟨16399,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_2_2v (by simp) n707_2_2t5
private theorem n707_2_2j6 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨511,5400,by decide,by decide⟩ : ℚ) (⟨16399,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes18) n707_2_2v (fun _ => activeSpan18) n707_2_2t6
private theorem n707_2_3j6 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨16399,172800,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes18) n707_2_3v (fun _ => activeSpan18) n707_2_3t6
private theorem n707_3_6j5 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨16399,172800,by decide,by decide⟩ : ℚ) (⟨131293,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_3_6v (by simp) n707_3_6t5
private theorem n707_3_7j5 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨131293,1382400,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n707_3_7v (by simp) n707_3_7t5
private theorem n707_2_3j5 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨16399,172800,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n707_3_6j5 n707_3_7j5
private theorem n707_1_1j5 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨511,5400,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n707_2_2j5 n707_2_3j5
private theorem n707_1_1j6 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨511,5400,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n707_2_2j6 n707_2_3j6
private theorem n707_0_0j5 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n707_1_0j5 n707_1_1j5
private theorem n707_0_0j6 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n707_1_0j6 n707_1_1j6
private theorem n707_0_0j4 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion25.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue707_valid endpointValue708_valid endpointPass707_4
private theorem n707_0_0j10 : SpanFeatureComponent (atomOwner ⟨707,by decide⟩) 18 (⟨253,2700,by decide,by decide⟩ : ℚ) (⟨19,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion246.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue707_valid endpointValue708_valid endpointPass707_10
theorem atomReplay707 : Numerics.SpanFeatureBounds (atomOwner ⟨707,by decide⟩) (atomSpan ⟨707,by decide⟩) (atomLeft ⟨707,by decide⟩) (atomRight ⟨707,by decide⟩) := by
  have hs : atomSpan ⟨707,by decide⟩ = 18 := by decide +kernel
  have hl : atomLeft ⟨707,by decide⟩ = (⟨253,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨707,by decide⟩ = (⟨19,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n707_0_0j0
  · exact n707_0_0j1
  · exact n707_0_0j2
  · exact n707_0_0j3
  · exact n707_0_0j4
  · exact n707_0_0j5
  · exact n707_0_0j6
  · exact n707_0_0j7
  · exact n707_0_0j8
  · exact n707_0_0j9
  · exact n707_0_0j10
private theorem n708_0_0j0 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_0_0v (by simp) n708_0_0t0
private theorem n708_0_0j1 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_0_0v (by simp) n708_0_0t1
private theorem n708_0_0j2 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_0_0v (by simp) n708_0_0t2
private theorem n708_0_0j3 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_0_0v (by simp) n708_0_0t3
private theorem n708_0_0j7 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_0_0v (by simp) n708_0_0t7
private theorem n708_0_0j8 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_0_0v (by simp) n708_0_0t8
private theorem n708_0_0j9 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_0_0v (by simp) n708_0_0t9
private theorem n708_1_0j5 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨103,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_1_0v (by simp) n708_1_0t5
private theorem n708_1_0j6 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨103,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes19) n708_1_0v (fun _ => activeSpan19) n708_1_0t6
private theorem n708_1_1j6 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨103,1080,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes19) n708_1_1v (fun _ => activeSpan19) n708_1_1t6
private theorem n708_2_2j5 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨103,1080,by decide,by decide⟩ : ℚ) (⟨613,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_2_2v (by simp) n708_2_2t5
private theorem n708_2_3j5 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨613,6400,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n708_2_3v (by simp) n708_2_3t5
private theorem n708_1_1j5 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨103,1080,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n708_2_2j5 n708_2_3j5
private theorem n708_0_0j5 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n708_1_0j5 n708_1_1j5
private theorem n708_0_0j6 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n708_1_0j6 n708_1_1j6
private theorem n708_0_0j4 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion26.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue708_valid endpointValue709_valid endpointPass708_4
private theorem n708_0_0j10 : SpanFeatureComponent (atomOwner ⟨708,by decide⟩) 19 (⟨19,200,by decide,by decide⟩ : ℚ) (⟨13,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion247.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue708_valid endpointValue709_valid endpointPass708_10
theorem atomReplay708 : Numerics.SpanFeatureBounds (atomOwner ⟨708,by decide⟩) (atomSpan ⟨708,by decide⟩) (atomLeft ⟨708,by decide⟩) (atomRight ⟨708,by decide⟩) := by
  have hs : atomSpan ⟨708,by decide⟩ = 19 := by decide +kernel
  have hl : atomLeft ⟨708,by decide⟩ = (⟨19,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨708,by decide⟩ = (⟨13,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n708_0_0j0
  · exact n708_0_0j1
  · exact n708_0_0j2
  · exact n708_0_0j3
  · exact n708_0_0j4
  · exact n708_0_0j5
  · exact n708_0_0j6
  · exact n708_0_0j7
  · exact n708_0_0j8
  · exact n708_0_0j9
  · exact n708_0_0j10
private theorem n709_0_0j0 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_0_0v (by simp) n709_0_0t0
private theorem n709_0_0j1 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_0_0v (by simp) n709_0_0t1
private theorem n709_0_0j2 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_0_0v (by simp) n709_0_0t2
private theorem n709_0_0j3 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_0_0v (by simp) n709_0_0t3
private theorem n709_0_0j6 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes19) n709_0_0v (fun _ => activeSpan19) n709_0_0t6
private theorem n709_0_0j7 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_0_0v (by simp) n709_0_0t7
private theorem n709_0_0j8 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_0_0v (by simp) n709_0_0t8
private theorem n709_0_0j9 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_0_0v (by simp) n709_0_0t9
private theorem n709_1_0j5 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨16741,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_1_0v (by simp) n709_1_0t5
private theorem n709_1_1j5 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨16741,172800,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n709_1_1v (by simp) n709_1_1t5
private theorem n709_0_0j5 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n709_1_0j5 n709_1_1j5
private theorem n709_0_0j4 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion26.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue709_valid endpointValue710_valid endpointPass709_4
private theorem n709_0_0j10 : SpanFeatureComponent (atomOwner ⟨709,by decide⟩) 19 (⟨13,135,by decide,by decide⟩ : ℚ) (⟨39,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion247.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue709_valid endpointValue710_valid endpointPass709_10
theorem atomReplay709 : Numerics.SpanFeatureBounds (atomOwner ⟨709,by decide⟩) (atomSpan ⟨709,by decide⟩) (atomLeft ⟨709,by decide⟩) (atomRight ⟨709,by decide⟩) := by
  have hs : atomSpan ⟨709,by decide⟩ = 19 := by decide +kernel
  have hl : atomLeft ⟨709,by decide⟩ = (⟨13,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨709,by decide⟩ = (⟨39,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n709_0_0j0
  · exact n709_0_0j1
  · exact n709_0_0j2
  · exact n709_0_0j3
  · exact n709_0_0j4
  · exact n709_0_0j5
  · exact n709_0_0j6
  · exact n709_0_0j7
  · exact n709_0_0j8
  · exact n709_0_0j9
  · exact n709_0_0j10
private theorem n710_0_0j0 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_0_0v (by simp) n710_0_0t0
private theorem n710_0_0j1 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_0_0v (by simp) n710_0_0t1
private theorem n710_0_0j2 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_0_0v (by simp) n710_0_0t2
private theorem n710_0_0j3 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_0_0v (by simp) n710_0_0t3
private theorem n710_0_0j6 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes19) n710_0_0v (fun _ => activeSpan19) n710_0_0t6
private theorem n710_0_0j7 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_0_0v (by simp) n710_0_0t7
private theorem n710_0_0j8 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_0_0v (by simp) n710_0_0t8
private theorem n710_0_0j9 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_0_0v (by simp) n710_0_0t9
private theorem n710_1_0j5 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨3391,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_1_0v (by simp) n710_1_0t5
private theorem n710_1_1j5 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨3391,34560,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n710_1_1v (by simp) n710_1_1t5
private theorem n710_0_0j5 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n710_1_0j5 n710_1_1j5
private theorem n710_0_0j4 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion26.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue710_valid endpointValue711_valid endpointPass710_4
private theorem n710_0_0j10 : SpanFeatureComponent (atomOwner ⟨710,by decide⟩) 19 (⟨39,400,by decide,by decide⟩ : ℚ) (⟨533,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion247.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue710_valid endpointValue711_valid endpointPass710_10
theorem atomReplay710 : Numerics.SpanFeatureBounds (atomOwner ⟨710,by decide⟩) (atomSpan ⟨710,by decide⟩) (atomLeft ⟨710,by decide⟩) (atomRight ⟨710,by decide⟩) := by
  have hs : atomSpan ⟨710,by decide⟩ = 19 := by decide +kernel
  have hl : atomLeft ⟨710,by decide⟩ = (⟨39,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨710,by decide⟩ = (⟨533,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n710_0_0j0
  · exact n710_0_0j1
  · exact n710_0_0j2
  · exact n710_0_0j3
  · exact n710_0_0j4
  · exact n710_0_0j5
  · exact n710_0_0j6
  · exact n710_0_0j7
  · exact n710_0_0j8
  · exact n710_0_0j9
  · exact n710_0_0j10
private theorem n711_0_0j0 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_0_0v (by simp) n711_0_0t0
private theorem n711_0_0j1 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_0_0v (by simp) n711_0_0t1
private theorem n711_0_0j2 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_0_0v (by simp) n711_0_0t2
private theorem n711_0_0j3 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_0_0v (by simp) n711_0_0t3
private theorem n711_0_0j7 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_0_0v (by simp) n711_0_0t7
private theorem n711_0_0j8 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_0_0v (by simp) n711_0_0t8
private theorem n711_0_0j9 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_0_0v (by simp) n711_0_0t9
private theorem n711_1_0j5 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨269,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_1_0v (by simp) n711_1_0t5
private theorem n711_1_0j6 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨269,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes19) n711_1_0v (fun _ => activeSpan19) n711_1_0t6
private theorem n711_2_2j5 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨269,2700,by decide,by decide⟩ : ℚ) (⟨17263,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_2_2v (by simp) n711_2_2t5
private theorem n711_2_2j6 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨269,2700,by decide,by decide⟩ : ℚ) (⟨17263,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes19) n711_2_2v (fun _ => activeSpan19) n711_2_2t6
private theorem n711_2_3j5 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨17263,172800,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n711_2_3v (by simp) n711_2_3t5
private theorem n711_2_3j6 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨17263,172800,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes19) n711_2_3v (fun _ => activeSpan19) n711_2_3t6
private theorem n711_1_1j5 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨269,2700,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n711_2_2j5 n711_2_3j5
private theorem n711_1_1j6 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨269,2700,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n711_2_2j6 n711_2_3j6
private theorem n711_0_0j5 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n711_1_0j5 n711_1_1j5
private theorem n711_0_0j6 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n711_1_0j6 n711_1_1j6
private theorem n711_0_0j4 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion26.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue711_valid endpointValue712_valid endpointPass711_4
private theorem n711_0_0j10 : SpanFeatureComponent (atomOwner ⟨711,by decide⟩) 19 (⟨533,5400,by decide,by decide⟩ : ℚ) (⟨1,10,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion247.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue711_valid endpointValue712_valid endpointPass711_10
theorem atomReplay711 : Numerics.SpanFeatureBounds (atomOwner ⟨711,by decide⟩) (atomSpan ⟨711,by decide⟩) (atomLeft ⟨711,by decide⟩) (atomRight ⟨711,by decide⟩) := by
  have hs : atomSpan ⟨711,by decide⟩ = 19 := by decide +kernel
  have hl : atomLeft ⟨711,by decide⟩ = (⟨533,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨711,by decide⟩ = (⟨1,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n711_0_0j0
  · exact n711_0_0j1
  · exact n711_0_0j2
  · exact n711_0_0j3
  · exact n711_0_0j4
  · exact n711_0_0j5
  · exact n711_0_0j6
  · exact n711_0_0j7
  · exact n711_0_0j8
  · exact n711_0_0j9
  · exact n711_0_0j10
private theorem n712_0_0j0 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_0_0v (by simp) n712_0_0t0
private theorem n712_0_0j1 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_0_0v (by simp) n712_0_0t1
private theorem n712_0_0j2 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_0_0v (by simp) n712_0_0t2
private theorem n712_0_0j3 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_0_0v (by simp) n712_0_0t3
private theorem n712_0_0j7 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_0_0v (by simp) n712_0_0t7
private theorem n712_0_0j8 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_0_0v (by simp) n712_0_0t8
private theorem n712_0_0j9 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_0_0v (by simp) n712_0_0t9
private theorem n712_1_0j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨271,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_1_0v (by simp) n712_1_0t5
private theorem n712_1_0j6 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨271,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes20) n712_1_0v (fun _ => activeSpan20) n712_1_0t6
private theorem n712_1_1j6 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨271,2700,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes20) n712_1_1v (fun _ => activeSpan20) n712_1_1t6
private theorem n712_2_2j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨271,2700,by decide,by decide⟩ : ℚ) (⟨129,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_2_2v (by simp) n712_2_2t5
private theorem n712_3_6j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨129,1280,by decide,by decide⟩ : ℚ) (⟨139661,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_3_6v (by simp) n712_3_6t5
private theorem n712_4_14j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨139661,1382400,by decide,by decide⟩ : ℚ) (⟨8287,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_4_14v (by simp) n712_4_14t5
private theorem n712_4_15j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨8287,81920,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n712_4_15v (by simp) n712_4_15t5
private theorem n712_3_7j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨139661,1382400,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n712_4_14j5 n712_4_15j5
private theorem n712_2_3j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨129,1280,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n712_3_6j5 n712_3_7j5
private theorem n712_1_1j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨271,2700,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n712_2_2j5 n712_2_3j5
private theorem n712_0_0j5 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n712_1_0j5 n712_1_1j5
private theorem n712_0_0j6 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n712_1_0j6 n712_1_1j6
private theorem n712_0_0j4 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion27.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue712_valid endpointValue713_valid endpointPass712_4
private theorem n712_0_0j10 : SpanFeatureComponent (atomOwner ⟨712,by decide⟩) 20 (⟨1,10,by decide,by decide⟩ : ℚ) (⟨547,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion248.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue712_valid endpointValue713_valid endpointPass712_10
theorem atomReplay712 : Numerics.SpanFeatureBounds (atomOwner ⟨712,by decide⟩) (atomSpan ⟨712,by decide⟩) (atomLeft ⟨712,by decide⟩) (atomRight ⟨712,by decide⟩) := by
  have hs : atomSpan ⟨712,by decide⟩ = 20 := by decide +kernel
  have hl : atomLeft ⟨712,by decide⟩ = (⟨1,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨712,by decide⟩ = (⟨547,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n712_0_0j0
  · exact n712_0_0j1
  · exact n712_0_0j2
  · exact n712_0_0j3
  · exact n712_0_0j4
  · exact n712_0_0j5
  · exact n712_0_0j6
  · exact n712_0_0j7
  · exact n712_0_0j8
  · exact n712_0_0j9
  · exact n712_0_0j10
private theorem n713_0_0j0 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_0_0v (by simp) n713_0_0t0
private theorem n713_0_0j1 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_0_0v (by simp) n713_0_0t1
private theorem n713_0_0j2 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_0_0v (by simp) n713_0_0t2
private theorem n713_0_0j3 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_0_0v (by simp) n713_0_0t3
private theorem n713_0_0j6 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes20) n713_0_0v (fun _ => activeSpan20) n713_0_0t6
private theorem n713_0_0j7 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_0_0v (by simp) n713_0_0t7
private theorem n713_0_0j8 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_0_0v (by simp) n713_0_0t8
private theorem n713_0_0j9 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_0_0v (by simp) n713_0_0t9
private theorem n713_1_0j5 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨3521,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_1_0v (by simp) n713_1_0t5
private theorem n713_2_2j5 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨3521,34560,by decide,by decide⟩ : ℚ) (⟨28253,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_2_2v (by simp) n713_2_2t5
private theorem n713_3_6j5 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨28253,276480,by decide,by decide⟩ : ℚ) (⟨1131841,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_3_6v (by simp) n713_3_6t5
private theorem n713_3_7j5 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨1131841,11059200,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n713_3_7v (by simp) n713_3_7t5
private theorem n713_2_3j5 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨28253,276480,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n713_3_6j5 n713_3_7j5
private theorem n713_1_1j5 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨3521,34560,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n713_2_2j5 n713_2_3j5
private theorem n713_0_0j5 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n713_1_0j5 n713_1_1j5
private theorem n713_0_0j4 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion27.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue713_valid endpointValue714_valid endpointPass713_4
private theorem n713_0_0j10 : SpanFeatureComponent (atomOwner ⟨713,by decide⟩) 20 (⟨547,5400,by decide,by decide⟩ : ℚ) (⟨41,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion248.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue713_valid endpointValue714_valid endpointPass713_10
theorem atomReplay713 : Numerics.SpanFeatureBounds (atomOwner ⟨713,by decide⟩) (atomSpan ⟨713,by decide⟩) (atomLeft ⟨713,by decide⟩) (atomRight ⟨713,by decide⟩) := by
  have hs : atomSpan ⟨713,by decide⟩ = 20 := by decide +kernel
  have hl : atomLeft ⟨713,by decide⟩ = (⟨547,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨713,by decide⟩ = (⟨41,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n713_0_0j0
  · exact n713_0_0j1
  · exact n713_0_0j2
  · exact n713_0_0j3
  · exact n713_0_0j4
  · exact n713_0_0j5
  · exact n713_0_0j6
  · exact n713_0_0j7
  · exact n713_0_0j8
  · exact n713_0_0j9
  · exact n713_0_0j10
private theorem n714_0_0j0 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_0_0v (by simp) n714_0_0t0
private theorem n714_0_0j1 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_0_0v (by simp) n714_0_0t1
private theorem n714_0_0j2 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_0_0v (by simp) n714_0_0t2
private theorem n714_0_0j3 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_0_0v (by simp) n714_0_0t3
private theorem n714_0_0j6 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes20) n714_0_0v (fun _ => activeSpan20) n714_0_0t6
private theorem n714_0_0j7 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_0_0v (by simp) n714_0_0t7
private theorem n714_0_0j8 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_0_0v (by simp) n714_0_0t8
private theorem n714_0_0j9 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_0_0v (by simp) n714_0_0t9
private theorem n714_1_0j5 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨17819,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_1_0v (by simp) n714_1_0t5
private theorem n714_2_2j5 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨17819,172800,by decide,by decide⟩ : ℚ) (⟨1059,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_2_2v (by simp) n714_2_2t5
private theorem n714_3_6j5 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨1059,10240,by decide,by decide⟩ : ℚ) (⟨1145321,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_3_6v (by simp) n714_3_6t5
private theorem n714_3_7j5 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨1145321,11059200,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n714_3_7v (by simp) n714_3_7t5
private theorem n714_2_3j5 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨1059,10240,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n714_3_6j5 n714_3_7j5
private theorem n714_1_1j5 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨17819,172800,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n714_2_2j5 n714_2_3j5
private theorem n714_0_0j5 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n714_1_0j5 n714_1_1j5
private theorem n714_0_0j4 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion27.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue714_valid endpointValue715_valid endpointPass714_4
private theorem n714_0_0j10 : SpanFeatureComponent (atomOwner ⟨714,by decide⟩) 20 (⟨41,400,by decide,by decide⟩ : ℚ) (⟨14,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion248.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue714_valid endpointValue715_valid endpointPass714_10
theorem atomReplay714 : Numerics.SpanFeatureBounds (atomOwner ⟨714,by decide⟩) (atomSpan ⟨714,by decide⟩) (atomLeft ⟨714,by decide⟩) (atomRight ⟨714,by decide⟩) := by
  have hs : atomSpan ⟨714,by decide⟩ = 20 := by decide +kernel
  have hl : atomLeft ⟨714,by decide⟩ = (⟨41,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨714,by decide⟩ = (⟨14,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n714_0_0j0
  · exact n714_0_0j1
  · exact n714_0_0j2
  · exact n714_0_0j3
  · exact n714_0_0j4
  · exact n714_0_0j5
  · exact n714_0_0j6
  · exact n714_0_0j7
  · exact n714_0_0j8
  · exact n714_0_0j9
  · exact n714_0_0j10
private theorem n715_0_0j0 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_0_0v (by simp) n715_0_0t0
private theorem n715_0_0j1 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_0_0v (by simp) n715_0_0t1
private theorem n715_0_0j2 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_0_0v (by simp) n715_0_0t2
private theorem n715_0_0j3 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_0_0v (by simp) n715_0_0t3
private theorem n715_0_0j7 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_0_0v (by simp) n715_0_0t7
private theorem n715_0_0j8 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_0_0v (by simp) n715_0_0t8
private theorem n715_0_0j9 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_0_0v (by simp) n715_0_0t9
private theorem n715_1_0j5 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨113,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_1_0v (by simp) n715_1_0t5
private theorem n715_1_0j6 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨113,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes20) n715_1_0v (fun _ => activeSpan20) n715_1_0t6
private theorem n715_2_2j5 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨113,1080,by decide,by decide⟩ : ℚ) (⟨18127,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_2_2v (by simp) n715_2_2t5
private theorem n715_2_2j6 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨113,1080,by decide,by decide⟩ : ℚ) (⟨18127,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes20) n715_2_2v (fun _ => activeSpan20) n715_2_2t6
private theorem n715_2_3j5 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨18127,172800,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n715_2_3v (by simp) n715_2_3t5
private theorem n715_2_3j6 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨18127,172800,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes20) n715_2_3v (fun _ => activeSpan20) n715_2_3t6
private theorem n715_1_1j5 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨113,1080,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n715_2_2j5 n715_2_3j5
private theorem n715_1_1j6 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨113,1080,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n715_2_2j6 n715_2_3j6
private theorem n715_0_0j5 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n715_1_0j5 n715_1_1j5
private theorem n715_0_0j6 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n715_1_0j6 n715_1_1j6
private theorem n715_0_0j4 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion27.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue715_valid endpointValue716_valid endpointPass715_4
private theorem n715_0_0j10 : SpanFeatureComponent (atomOwner ⟨715,by decide⟩) 20 (⟨14,135,by decide,by decide⟩ : ℚ) (⟨21,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion248.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue715_valid endpointValue716_valid endpointPass715_10
theorem atomReplay715 : Numerics.SpanFeatureBounds (atomOwner ⟨715,by decide⟩) (atomSpan ⟨715,by decide⟩) (atomLeft ⟨715,by decide⟩) (atomRight ⟨715,by decide⟩) := by
  have hs : atomSpan ⟨715,by decide⟩ = 20 := by decide +kernel
  have hl : atomLeft ⟨715,by decide⟩ = (⟨14,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨715,by decide⟩ = (⟨21,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n715_0_0j0
  · exact n715_0_0j1
  · exact n715_0_0j2
  · exact n715_0_0j3
  · exact n715_0_0j4
  · exact n715_0_0j5
  · exact n715_0_0j6
  · exact n715_0_0j7
  · exact n715_0_0j8
  · exact n715_0_0j9
  · exact n715_0_0j10
private theorem n716_0_0j0 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_0_0v (by simp) n716_0_0t0
private theorem n716_0_0j1 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_0_0v (by simp) n716_0_0t1
private theorem n716_0_0j2 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_0_0v (by simp) n716_0_0t2
private theorem n716_0_0j3 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_0_0v (by simp) n716_0_0t3
private theorem n716_0_0j7 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_0_0v (by simp) n716_0_0t7
private theorem n716_0_0j8 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_0_0v (by simp) n716_0_0t8
private theorem n716_0_0j9 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_0_0v (by simp) n716_0_0t9
private theorem n716_1_0j5 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨569,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_1_0v (by simp) n716_1_0t5
private theorem n716_1_0j6 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨569,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes21) n716_1_0v (fun _ => activeSpan21) n716_1_0t6
private theorem n716_1_1j6 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨569,5400,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes21) n716_1_1v (fun _ => activeSpan21) n716_1_1t6
private theorem n716_2_2j5 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨569,5400,by decide,by decide⟩ : ℚ) (⟨677,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_2_2v (by simp) n716_2_2t5
private theorem n716_3_6j5 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨677,6400,by decide,by decide⟩ : ℚ) (⟨146573,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_3_6v (by simp) n716_3_6t5
private theorem n716_3_7j5 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨146573,1382400,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n716_3_7v (by simp) n716_3_7t5
private theorem n716_2_3j5 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨677,6400,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n716_3_6j5 n716_3_7j5
private theorem n716_1_1j5 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨569,5400,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n716_2_2j5 n716_2_3j5
private theorem n716_0_0j5 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n716_1_0j5 n716_1_1j5
private theorem n716_0_0j6 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n716_1_0j6 n716_1_1j6
private theorem n716_0_0j4 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion28.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue716_valid endpointValue717_valid endpointPass716_4
private theorem n716_0_0j10 : SpanFeatureComponent (atomOwner ⟨716,by decide⟩) 21 (⟨21,200,by decide,by decide⟩ : ℚ) (⟨287,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion249.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue716_valid endpointValue717_valid endpointPass716_10
theorem atomReplay716 : Numerics.SpanFeatureBounds (atomOwner ⟨716,by decide⟩) (atomSpan ⟨716,by decide⟩) (atomLeft ⟨716,by decide⟩) (atomRight ⟨716,by decide⟩) := by
  have hs : atomSpan ⟨716,by decide⟩ = 21 := by decide +kernel
  have hl : atomLeft ⟨716,by decide⟩ = (⟨21,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨716,by decide⟩ = (⟨287,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n716_0_0j0
  · exact n716_0_0j1
  · exact n716_0_0j2
  · exact n716_0_0j3
  · exact n716_0_0j4
  · exact n716_0_0j5
  · exact n716_0_0j6
  · exact n716_0_0j7
  · exact n716_0_0j8
  · exact n716_0_0j9
  · exact n716_0_0j10
private theorem n717_0_0j0 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_0_0v (by simp) n717_0_0t0
private theorem n717_0_0j1 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_0_0v (by simp) n717_0_0t1
private theorem n717_0_0j2 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_0_0v (by simp) n717_0_0t2
private theorem n717_0_0j3 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_0_0v (by simp) n717_0_0t3
private theorem n717_0_0j6 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes21) n717_0_0v (fun _ => activeSpan21) n717_0_0t6
private theorem n717_0_0j7 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_0_0v (by simp) n717_0_0t7
private theorem n717_0_0j8 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_0_0v (by simp) n717_0_0t8
private theorem n717_0_0j9 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_0_0v (by simp) n717_0_0t9
private theorem n717_1_0j5 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨18469,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_1_0v (by simp) n717_1_0t5
private theorem n717_2_2j5 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨18469,172800,by decide,by decide⟩ : ℚ) (⟨148177,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_2_2v (by simp) n717_2_2t5
private theorem n717_2_3j5 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨148177,1382400,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n717_2_3v (by simp) n717_2_3t5
private theorem n717_1_1j5 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨18469,172800,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n717_2_2j5 n717_2_3j5
private theorem n717_0_0j5 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n717_1_0j5 n717_1_1j5
private theorem n717_0_0j4 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion28.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue717_valid endpointValue718_valid endpointPass717_4
private theorem n717_0_0j10 : SpanFeatureComponent (atomOwner ⟨717,by decide⟩) 21 (⟨287,2700,by decide,by decide⟩ : ℚ) (⟨43,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion249.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue717_valid endpointValue718_valid endpointPass717_10
theorem atomReplay717 : Numerics.SpanFeatureBounds (atomOwner ⟨717,by decide⟩) (atomSpan ⟨717,by decide⟩) (atomLeft ⟨717,by decide⟩) (atomRight ⟨717,by decide⟩) := by
  have hs : atomSpan ⟨717,by decide⟩ = 21 := by decide +kernel
  have hl : atomLeft ⟨717,by decide⟩ = (⟨287,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨717,by decide⟩ = (⟨43,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n717_0_0j0
  · exact n717_0_0j1
  · exact n717_0_0j2
  · exact n717_0_0j3
  · exact n717_0_0j4
  · exact n717_0_0j5
  · exact n717_0_0j6
  · exact n717_0_0j7
  · exact n717_0_0j8
  · exact n717_0_0j9
  · exact n717_0_0j10
private theorem n718_0_0j0 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_0_0v (by simp) n718_0_0t0
private theorem n718_0_0j1 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_0_0v (by simp) n718_0_0t1
private theorem n718_0_0j2 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_0_0v (by simp) n718_0_0t2
private theorem n718_0_0j3 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_0_0v (by simp) n718_0_0t3
private theorem n718_0_0j6 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes21) n718_0_0v (fun _ => activeSpan21) n718_0_0t6
private theorem n718_0_0j7 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_0_0v (by simp) n718_0_0t7
private theorem n718_0_0j8 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_0_0v (by simp) n718_0_0t8
private theorem n718_0_0j9 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_0_0v (by simp) n718_0_0t9
private theorem n718_1_0j5 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨18683,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_1_0v (by simp) n718_1_0t5
private theorem n718_2_2j5 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨18683,172800,by decide,by decide⟩ : ℚ) (⟨5551,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_2_2v (by simp) n718_2_2t5
private theorem n718_2_3j5 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨5551,51200,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n718_2_3v (by simp) n718_2_3t5
private theorem n718_1_1j5 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨18683,172800,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n718_2_2j5 n718_2_3j5
private theorem n718_0_0j5 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n718_1_0j5 n718_1_1j5
private theorem n718_0_0j4 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion28.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue718_valid endpointValue719_valid endpointPass718_4
private theorem n718_0_0j10 : SpanFeatureComponent (atomOwner ⟨718,by decide⟩) 21 (⟨43,400,by decide,by decide⟩ : ℚ) (⟨587,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion249.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue718_valid endpointValue719_valid endpointPass718_10
theorem atomReplay718 : Numerics.SpanFeatureBounds (atomOwner ⟨718,by decide⟩) (atomSpan ⟨718,by decide⟩) (atomLeft ⟨718,by decide⟩) (atomRight ⟨718,by decide⟩) := by
  have hs : atomSpan ⟨718,by decide⟩ = 21 := by decide +kernel
  have hl : atomLeft ⟨718,by decide⟩ = (⟨43,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨718,by decide⟩ = (⟨587,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n718_0_0j0
  · exact n718_0_0j1
  · exact n718_0_0j2
  · exact n718_0_0j3
  · exact n718_0_0j4
  · exact n718_0_0j5
  · exact n718_0_0j6
  · exact n718_0_0j7
  · exact n718_0_0j8
  · exact n718_0_0j9
  · exact n718_0_0j10
private theorem n719_0_0j0 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_0_0v (by simp) n719_0_0t0
private theorem n719_0_0j1 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_0_0v (by simp) n719_0_0t1
private theorem n719_0_0j2 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_0_0v (by simp) n719_0_0t2
private theorem n719_0_0j3 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_0_0v (by simp) n719_0_0t3
private theorem n719_0_0j7 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_0_0v (by simp) n719_0_0t7
private theorem n719_0_0j8 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_0_0v (by simp) n719_0_0t8
private theorem n719_0_0j9 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_0_0v (by simp) n719_0_0t9
private theorem n719_1_0j5 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨74,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_1_0v (by simp) n719_1_0t5
private theorem n719_1_0j6 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨74,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes21) n719_1_0v (fun _ => activeSpan21) n719_1_0t6
private theorem n719_2_2j5 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨74,675,by decide,by decide⟩ : ℚ) (⟨18991,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_2_2v (by simp) n719_2_2t5
private theorem n719_2_2j6 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨74,675,by decide,by decide⟩ : ℚ) (⟨18991,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes21) n719_2_2v (fun _ => activeSpan21) n719_2_2t6
private theorem n719_2_3j5 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨18991,172800,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n719_2_3v (by simp) n719_2_3t5
private theorem n719_2_3j6 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨18991,172800,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes21) n719_2_3v (fun _ => activeSpan21) n719_2_3t6
private theorem n719_1_1j5 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨74,675,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n719_2_2j5 n719_2_3j5
private theorem n719_1_1j6 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨74,675,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n719_2_2j6 n719_2_3j6
private theorem n719_0_0j5 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n719_1_0j5 n719_1_1j5
private theorem n719_0_0j6 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n719_1_0j6 n719_1_1j6
private theorem n719_0_0j4 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion28.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue719_valid endpointValue720_valid endpointPass719_4
private theorem n719_0_0j10 : SpanFeatureComponent (atomOwner ⟨719,by decide⟩) 21 (⟨587,5400,by decide,by decide⟩ : ℚ) (⟨11,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion249.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue719_valid endpointValue720_valid endpointPass719_10
theorem atomReplay719 : Numerics.SpanFeatureBounds (atomOwner ⟨719,by decide⟩) (atomSpan ⟨719,by decide⟩) (atomLeft ⟨719,by decide⟩) (atomRight ⟨719,by decide⟩) := by
  have hs : atomSpan ⟨719,by decide⟩ = 21 := by decide +kernel
  have hl : atomLeft ⟨719,by decide⟩ = (⟨587,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨719,by decide⟩ = (⟨11,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n719_0_0j0
  · exact n719_0_0j1
  · exact n719_0_0j2
  · exact n719_0_0j3
  · exact n719_0_0j4
  · exact n719_0_0j5
  · exact n719_0_0j6
  · exact n719_0_0j7
  · exact n719_0_0j8
  · exact n719_0_0j9
  · exact n719_0_0j10
private theorem n720_0_0j0 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_0_0v (by simp) n720_0_0t0
private theorem n720_0_0j1 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_0_0v (by simp) n720_0_0t1
private theorem n720_0_0j2 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_0_0v (by simp) n720_0_0t2
private theorem n720_0_0j3 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_0_0v (by simp) n720_0_0t3
private theorem n720_0_0j7 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_0_0v (by simp) n720_0_0t7
private theorem n720_0_0j8 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_0_0v (by simp) n720_0_0t8
private theorem n720_0_0j9 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_0_0v (by simp) n720_0_0t9
private theorem n720_1_0j5 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨149,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_1_0v (by simp) n720_1_0t5
private theorem n720_1_0j6 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨149,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes22) n720_1_0v (fun _ => activeSpan22) n720_1_0t6
private theorem n720_1_1j6 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨149,1350,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes22) n720_1_1v (fun _ => activeSpan22) n720_1_1t6
private theorem n720_2_2j5 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨149,1350,by decide,by decide⟩ : ℚ) (⟨709,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_2_2v (by simp) n720_2_2t5
private theorem n720_3_6j5 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨709,6400,by decide,by decide⟩ : ℚ) (⟨30697,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_3_6v (by simp) n720_3_6t5
private theorem n720_3_7j5 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨30697,276480,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n720_3_7v (by simp) n720_3_7t5
private theorem n720_2_3j5 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨709,6400,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n720_3_6j5 n720_3_7j5
private theorem n720_1_1j5 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨149,1350,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n720_2_2j5 n720_2_3j5
private theorem n720_0_0j5 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n720_1_0j5 n720_1_1j5
private theorem n720_0_0j6 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n720_1_0j6 n720_1_1j6
private theorem n720_0_0j4 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion29.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue720_valid endpointValue721_valid endpointPass720_4
private theorem n720_0_0j10 : SpanFeatureComponent (atomOwner ⟨720,by decide⟩) 22 (⟨11,100,by decide,by decide⟩ : ℚ) (⟨601,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion250.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue720_valid endpointValue721_valid endpointPass720_10
theorem atomReplay720 : Numerics.SpanFeatureBounds (atomOwner ⟨720,by decide⟩) (atomSpan ⟨720,by decide⟩) (atomLeft ⟨720,by decide⟩) (atomRight ⟨720,by decide⟩) := by
  have hs : atomSpan ⟨720,by decide⟩ = 22 := by decide +kernel
  have hl : atomLeft ⟨720,by decide⟩ = (⟨11,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨720,by decide⟩ = (⟨601,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n720_0_0j0
  · exact n720_0_0j1
  · exact n720_0_0j2
  · exact n720_0_0j3
  · exact n720_0_0j4
  · exact n720_0_0j5
  · exact n720_0_0j6
  · exact n720_0_0j7
  · exact n720_0_0j8
  · exact n720_0_0j9
  · exact n720_0_0j10
private theorem n721_0_0j0 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_0_0v (by simp) n721_0_0t0
private theorem n721_0_0j1 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_0_0v (by simp) n721_0_0t1
private theorem n721_0_0j2 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_0_0v (by simp) n721_0_0t2
private theorem n721_0_0j3 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_0_0v (by simp) n721_0_0t3
private theorem n721_0_0j6 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes22) n721_0_0v (fun _ => activeSpan22) n721_0_0t6
private theorem n721_0_0j7 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_0_0v (by simp) n721_0_0t7
private theorem n721_0_0j8 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_0_0v (by simp) n721_0_0t8
private theorem n721_0_0j9 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_0_0v (by simp) n721_0_0t9
private theorem n721_1_0j5 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨19333,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_1_0v (by simp) n721_1_0t5
private theorem n721_2_2j5 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨19333,172800,by decide,by decide⟩ : ℚ) (⟨155089,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_2_2v (by simp) n721_2_2t5
private theorem n721_2_3j5 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨155089,1382400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n721_2_3v (by simp) n721_2_3t5
private theorem n721_1_1j5 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨19333,172800,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n721_2_2j5 n721_2_3j5
private theorem n721_0_0j5 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n721_1_0j5 n721_1_1j5
private theorem n721_0_0j4 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion29.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue721_valid endpointValue722_valid endpointPass721_4
private theorem n721_0_0j10 : SpanFeatureComponent (atomOwner ⟨721,by decide⟩) 22 (⟨601,5400,by decide,by decide⟩ : ℚ) (⟨9,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion250.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue721_valid endpointValue722_valid endpointPass721_10
theorem atomReplay721 : Numerics.SpanFeatureBounds (atomOwner ⟨721,by decide⟩) (atomSpan ⟨721,by decide⟩) (atomLeft ⟨721,by decide⟩) (atomRight ⟨721,by decide⟩) := by
  have hs : atomSpan ⟨721,by decide⟩ = 22 := by decide +kernel
  have hl : atomLeft ⟨721,by decide⟩ = (⟨601,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨721,by decide⟩ = (⟨9,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n721_0_0j0
  · exact n721_0_0j1
  · exact n721_0_0j2
  · exact n721_0_0j3
  · exact n721_0_0j4
  · exact n721_0_0j5
  · exact n721_0_0j6
  · exact n721_0_0j7
  · exact n721_0_0j8
  · exact n721_0_0j9
  · exact n721_0_0j10
private theorem n722_0_0j0 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_0_0v (by simp) n722_0_0t0
private theorem n722_0_0j1 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_0_0v (by simp) n722_0_0t1
private theorem n722_0_0j2 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_0_0v (by simp) n722_0_0t2
private theorem n722_0_0j3 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_0_0v (by simp) n722_0_0t3
private theorem n722_0_0j6 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes22) n722_0_0v (fun _ => activeSpan22) n722_0_0t6
private theorem n722_0_0j7 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_0_0v (by simp) n722_0_0t7
private theorem n722_0_0j8 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_0_0v (by simp) n722_0_0t8
private theorem n722_0_0j9 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_0_0v (by simp) n722_0_0t9
private theorem n722_1_0j5 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨19547,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_1_0v (by simp) n722_1_0t5
private theorem n722_2_2j5 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨19547,172800,by decide,by decide⟩ : ℚ) (⟨5807,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_2_2v (by simp) n722_2_2t5
private theorem n722_2_3j5 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨5807,51200,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n722_2_3v (by simp) n722_2_3t5
private theorem n722_1_1j5 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨19547,172800,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n722_2_2j5 n722_2_3j5
private theorem n722_0_0j5 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n722_1_0j5 n722_1_1j5
private theorem n722_0_0j4 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion29.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue722_valid endpointValue723_valid endpointPass722_4
private theorem n722_0_0j10 : SpanFeatureComponent (atomOwner ⟨722,by decide⟩) 22 (⟨9,80,by decide,by decide⟩ : ℚ) (⟨307,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion250.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue722_valid endpointValue723_valid endpointPass722_10
theorem atomReplay722 : Numerics.SpanFeatureBounds (atomOwner ⟨722,by decide⟩) (atomSpan ⟨722,by decide⟩) (atomLeft ⟨722,by decide⟩) (atomRight ⟨722,by decide⟩) := by
  have hs : atomSpan ⟨722,by decide⟩ = 22 := by decide +kernel
  have hl : atomLeft ⟨722,by decide⟩ = (⟨9,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨722,by decide⟩ = (⟨307,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n722_0_0j0
  · exact n722_0_0j1
  · exact n722_0_0j2
  · exact n722_0_0j3
  · exact n722_0_0j4
  · exact n722_0_0j5
  · exact n722_0_0j6
  · exact n722_0_0j7
  · exact n722_0_0j8
  · exact n722_0_0j9
  · exact n722_0_0j10
private theorem n723_0_0j0 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_0_0v (by simp) n723_0_0t0
private theorem n723_0_0j1 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_0_0v (by simp) n723_0_0t1
private theorem n723_0_0j2 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_0_0v (by simp) n723_0_0t2
private theorem n723_0_0j3 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_0_0v (by simp) n723_0_0t3
private theorem n723_0_0j7 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_0_0v (by simp) n723_0_0t7
private theorem n723_0_0j8 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_0_0v (by simp) n723_0_0t8
private theorem n723_0_0j9 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_0_0v (by simp) n723_0_0t9
private theorem n723_1_0j5 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨619,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_1_0v (by simp) n723_1_0t5
private theorem n723_1_0j6 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨619,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes22) n723_1_0v (fun _ => activeSpan22) n723_1_0t6
private theorem n723_2_2j5 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨619,5400,by decide,by decide⟩ : ℚ) (⟨3971,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_2_2v (by simp) n723_2_2t5
private theorem n723_2_2j6 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨619,5400,by decide,by decide⟩ : ℚ) (⟨3971,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes22) n723_2_2v (fun _ => activeSpan22) n723_2_2t6
private theorem n723_2_3j5 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨3971,34560,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n723_2_3v (by simp) n723_2_3t5
private theorem n723_2_3j6 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨3971,34560,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes22) n723_2_3v (fun _ => activeSpan22) n723_2_3t6
private theorem n723_1_1j5 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨619,5400,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n723_2_2j5 n723_2_3j5
private theorem n723_1_1j6 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨619,5400,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n723_2_2j6 n723_2_3j6
private theorem n723_0_0j5 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n723_1_0j5 n723_1_1j5
private theorem n723_0_0j6 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n723_1_0j6 n723_1_1j6
private theorem n723_0_0j4 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion29.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue723_valid endpointValue724_valid endpointPass723_4
private theorem n723_0_0j10 : SpanFeatureComponent (atomOwner ⟨723,by decide⟩) 22 (⟨307,2700,by decide,by decide⟩ : ℚ) (⟨23,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion250.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue723_valid endpointValue724_valid endpointPass723_10
theorem atomReplay723 : Numerics.SpanFeatureBounds (atomOwner ⟨723,by decide⟩) (atomSpan ⟨723,by decide⟩) (atomLeft ⟨723,by decide⟩) (atomRight ⟨723,by decide⟩) := by
  have hs : atomSpan ⟨723,by decide⟩ = 22 := by decide +kernel
  have hl : atomLeft ⟨723,by decide⟩ = (⟨307,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨723,by decide⟩ = (⟨23,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n723_0_0j0
  · exact n723_0_0j1
  · exact n723_0_0j2
  · exact n723_0_0j3
  · exact n723_0_0j4
  · exact n723_0_0j5
  · exact n723_0_0j6
  · exact n723_0_0j7
  · exact n723_0_0j8
  · exact n723_0_0j9
  · exact n723_0_0j10
private theorem n724_0_0j0 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_0_0v (by simp) n724_0_0t0
private theorem n724_0_0j1 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_0_0v (by simp) n724_0_0t1
private theorem n724_0_0j2 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_0_0v (by simp) n724_0_0t2
private theorem n724_0_0j3 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_0_0v (by simp) n724_0_0t3
private theorem n724_0_0j7 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_0_0v (by simp) n724_0_0t7
private theorem n724_0_0j8 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_0_0v (by simp) n724_0_0t8
private theorem n724_0_0j9 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_0_0v (by simp) n724_0_0t9
private theorem n724_1_0j5 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨623,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_1_0v (by simp) n724_1_0t5
private theorem n724_1_0j6 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨623,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes23) n724_1_0v (fun _ => activeSpan23) n724_1_0t6
private theorem n724_1_1j6 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨623,5400,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes23) n724_1_1v (fun _ => activeSpan23) n724_1_1t6
private theorem n724_2_2j5 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨623,5400,by decide,by decide⟩ : ℚ) (⟨741,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_2_2v (by simp) n724_2_2t5
private theorem n724_2_3j5 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨741,6400,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n724_2_3v (by simp) n724_2_3t5
private theorem n724_1_1j5 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨623,5400,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n724_2_2j5 n724_2_3j5
private theorem n724_0_0j5 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n724_1_0j5 n724_1_1j5
private theorem n724_0_0j6 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n724_1_0j6 n724_1_1j6
private theorem n724_0_0j4 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion30.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue724_valid endpointValue725_valid endpointPass724_4
private theorem n724_0_0j10 : SpanFeatureComponent (atomOwner ⟨724,by decide⟩) 23 (⟨23,200,by decide,by decide⟩ : ℚ) (⟨157,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion251.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue724_valid endpointValue725_valid endpointPass724_10
theorem atomReplay724 : Numerics.SpanFeatureBounds (atomOwner ⟨724,by decide⟩) (atomSpan ⟨724,by decide⟩) (atomLeft ⟨724,by decide⟩) (atomRight ⟨724,by decide⟩) := by
  have hs : atomSpan ⟨724,by decide⟩ = 23 := by decide +kernel
  have hl : atomLeft ⟨724,by decide⟩ = (⟨23,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨724,by decide⟩ = (⟨157,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n724_0_0j0
  · exact n724_0_0j1
  · exact n724_0_0j2
  · exact n724_0_0j3
  · exact n724_0_0j4
  · exact n724_0_0j5
  · exact n724_0_0j6
  · exact n724_0_0j7
  · exact n724_0_0j8
  · exact n724_0_0j9
  · exact n724_0_0j10
private theorem n725_0_0j0 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_0_0v (by simp) n725_0_0t0
private theorem n725_0_0j1 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_0_0v (by simp) n725_0_0t1
private theorem n725_0_0j2 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_0_0v (by simp) n725_0_0t2
private theorem n725_0_0j3 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_0_0v (by simp) n725_0_0t3
private theorem n725_0_0j6 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes23) n725_0_0v (fun _ => activeSpan23) n725_0_0t6
private theorem n725_0_0j7 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_0_0v (by simp) n725_0_0t7
private theorem n725_0_0j8 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_0_0v (by simp) n725_0_0t8
private theorem n725_0_0j9 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_0_0v (by simp) n725_0_0t9
private theorem n725_1_0j5 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨20197,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_1_0v (by simp) n725_1_0t5
private theorem n725_1_1j5 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨20197,172800,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n725_1_1v (by simp) n725_1_1t5
private theorem n725_0_0j5 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n725_1_0j5 n725_1_1j5
private theorem n725_0_0j4 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion30.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue725_valid endpointValue726_valid endpointPass725_4
private theorem n725_0_0j10 : SpanFeatureComponent (atomOwner ⟨725,by decide⟩) 23 (⟨157,1350,by decide,by decide⟩ : ℚ) (⟨47,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion251.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue725_valid endpointValue726_valid endpointPass725_10
theorem atomReplay725 : Numerics.SpanFeatureBounds (atomOwner ⟨725,by decide⟩) (atomSpan ⟨725,by decide⟩) (atomLeft ⟨725,by decide⟩) (atomRight ⟨725,by decide⟩) := by
  have hs : atomSpan ⟨725,by decide⟩ = 23 := by decide +kernel
  have hl : atomLeft ⟨725,by decide⟩ = (⟨157,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨725,by decide⟩ = (⟨47,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n725_0_0j0
  · exact n725_0_0j1
  · exact n725_0_0j2
  · exact n725_0_0j3
  · exact n725_0_0j4
  · exact n725_0_0j5
  · exact n725_0_0j6
  · exact n725_0_0j7
  · exact n725_0_0j8
  · exact n725_0_0j9
  · exact n725_0_0j10
private theorem n726_0_0j0 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_0_0v (by simp) n726_0_0t0
private theorem n726_0_0j1 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_0_0v (by simp) n726_0_0t1
private theorem n726_0_0j2 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_0_0v (by simp) n726_0_0t2
private theorem n726_0_0j3 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_0_0v (by simp) n726_0_0t3
private theorem n726_0_0j6 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes23) n726_0_0v (fun _ => activeSpan23) n726_0_0t6
private theorem n726_0_0j7 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_0_0v (by simp) n726_0_0t7
private theorem n726_0_0j8 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_0_0v (by simp) n726_0_0t8
private theorem n726_0_0j9 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_0_0v (by simp) n726_0_0t9
private theorem n726_1_0j5 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨20411,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_1_0v (by simp) n726_1_0t5
private theorem n726_1_1j5 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨20411,172800,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n726_1_1v (by simp) n726_1_1t5
private theorem n726_0_0j5 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n726_1_0j5 n726_1_1j5
private theorem n726_0_0j4 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion30.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue726_valid endpointValue727_valid endpointPass726_4
private theorem n726_0_0j10 : SpanFeatureComponent (atomOwner ⟨726,by decide⟩) 23 (⟨47,400,by decide,by decide⟩ : ℚ) (⟨641,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion251.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue726_valid endpointValue727_valid endpointPass726_10
theorem atomReplay726 : Numerics.SpanFeatureBounds (atomOwner ⟨726,by decide⟩) (atomSpan ⟨726,by decide⟩) (atomLeft ⟨726,by decide⟩) (atomRight ⟨726,by decide⟩) := by
  have hs : atomSpan ⟨726,by decide⟩ = 23 := by decide +kernel
  have hl : atomLeft ⟨726,by decide⟩ = (⟨47,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨726,by decide⟩ = (⟨641,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n726_0_0j0
  · exact n726_0_0j1
  · exact n726_0_0j2
  · exact n726_0_0j3
  · exact n726_0_0j4
  · exact n726_0_0j5
  · exact n726_0_0j6
  · exact n726_0_0j7
  · exact n726_0_0j8
  · exact n726_0_0j9
  · exact n726_0_0j10
private theorem n727_0_0j0 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_0_0v (by simp) n727_0_0t0
private theorem n727_0_0j1 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_0_0v (by simp) n727_0_0t1
private theorem n727_0_0j2 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_0_0v (by simp) n727_0_0t2
private theorem n727_0_0j3 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_0_0v (by simp) n727_0_0t3
private theorem n727_0_0j7 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_0_0v (by simp) n727_0_0t7
private theorem n727_0_0j8 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_0_0v (by simp) n727_0_0t8
private theorem n727_0_0j9 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_0_0v (by simp) n727_0_0t9
private theorem n727_1_0j5 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨323,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_1_0v (by simp) n727_1_0t5
private theorem n727_1_0j6 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨323,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes23) n727_1_0v (fun _ => activeSpan23) n727_1_0t6
private theorem n727_2_2j5 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨323,2700,by decide,by decide⟩ : ℚ) (⟨20719,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_2_2v (by simp) n727_2_2t5
private theorem n727_2_2j6 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨323,2700,by decide,by decide⟩ : ℚ) (⟨20719,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes23) n727_2_2v (fun _ => activeSpan23) n727_2_2t6
private theorem n727_2_3j5 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨20719,172800,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n727_2_3v (by simp) n727_2_3t5
private theorem n727_2_3j6 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨20719,172800,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes23) n727_2_3v (fun _ => activeSpan23) n727_2_3t6
private theorem n727_1_1j5 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨323,2700,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n727_2_2j5 n727_2_3j5
private theorem n727_1_1j6 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨323,2700,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n727_2_2j6 n727_2_3j6
private theorem n727_0_0j5 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n727_1_0j5 n727_1_1j5
private theorem n727_0_0j6 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n727_1_0j6 n727_1_1j6
private theorem n727_0_0j4 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion30.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue727_valid endpointValue728_valid endpointPass727_4
private theorem n727_0_0j10 : SpanFeatureComponent (atomOwner ⟨727,by decide⟩) 23 (⟨641,5400,by decide,by decide⟩ : ℚ) (⟨3,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion251.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue727_valid endpointValue728_valid endpointPass727_10
theorem atomReplay727 : Numerics.SpanFeatureBounds (atomOwner ⟨727,by decide⟩) (atomSpan ⟨727,by decide⟩) (atomLeft ⟨727,by decide⟩) (atomRight ⟨727,by decide⟩) := by
  have hs : atomSpan ⟨727,by decide⟩ = 23 := by decide +kernel
  have hl : atomLeft ⟨727,by decide⟩ = (⟨641,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨727,by decide⟩ = (⟨3,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n727_0_0j0
  · exact n727_0_0j1
  · exact n727_0_0j2
  · exact n727_0_0j3
  · exact n727_0_0j4
  · exact n727_0_0j5
  · exact n727_0_0j6
  · exact n727_0_0j7
  · exact n727_0_0j8
  · exact n727_0_0j9
  · exact n727_0_0j10
private theorem n728_0_0j0 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_0_0v (by simp) n728_0_0t0
private theorem n728_0_0j1 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_0_0v (by simp) n728_0_0t1
private theorem n728_0_0j2 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_0_0v (by simp) n728_0_0t2
private theorem n728_0_0j3 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_0_0v (by simp) n728_0_0t3
private theorem n728_0_0j7 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_0_0v (by simp) n728_0_0t7
private theorem n728_0_0j8 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_0_0v (by simp) n728_0_0t8
private theorem n728_0_0j9 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_0_0v (by simp) n728_0_0t9
private theorem n728_1_0j5 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨13,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_1_0v (by simp) n728_1_0t5
private theorem n728_1_0j6 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨13,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes24) n728_1_0v (fun _ => activeSpan24) n728_1_0t6
private theorem n728_1_1j6 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨13,108,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes24) n728_1_1v (fun _ => activeSpan24) n728_1_1t6
private theorem n728_2_2j5 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨13,108,by decide,by decide⟩ : ℚ) (⟨773,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_2_2v (by simp) n728_2_2t5
private theorem n728_2_3j5 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨773,6400,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n728_2_3v (by simp) n728_2_3t5
private theorem n728_1_1j5 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨13,108,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n728_2_2j5 n728_2_3j5
private theorem n728_0_0j5 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n728_1_0j5 n728_1_1j5
private theorem n728_0_0j6 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n728_1_0j6 n728_1_1j6
private theorem n728_0_0j4 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion31.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue728_valid endpointValue729_valid endpointPass728_4
private theorem n728_0_0j10 : SpanFeatureComponent (atomOwner ⟨728,by decide⟩) 24 (⟨3,25,by decide,by decide⟩ : ℚ) (⟨131,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion252.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue728_valid endpointValue729_valid endpointPass728_10
theorem atomReplay728 : Numerics.SpanFeatureBounds (atomOwner ⟨728,by decide⟩) (atomSpan ⟨728,by decide⟩) (atomLeft ⟨728,by decide⟩) (atomRight ⟨728,by decide⟩) := by
  have hs : atomSpan ⟨728,by decide⟩ = 24 := by decide +kernel
  have hl : atomLeft ⟨728,by decide⟩ = (⟨3,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨728,by decide⟩ = (⟨131,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n728_0_0j0
  · exact n728_0_0j1
  · exact n728_0_0j2
  · exact n728_0_0j3
  · exact n728_0_0j4
  · exact n728_0_0j5
  · exact n728_0_0j6
  · exact n728_0_0j7
  · exact n728_0_0j8
  · exact n728_0_0j9
  · exact n728_0_0j10
private theorem n729_0_0j0 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_0_0v (by simp) n729_0_0t0
private theorem n729_0_0j1 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_0_0v (by simp) n729_0_0t1
private theorem n729_0_0j2 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_0_0v (by simp) n729_0_0t2
private theorem n729_0_0j3 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_0_0v (by simp) n729_0_0t3
private theorem n729_0_0j7 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_0_0v (by simp) n729_0_0t7
private theorem n729_0_0j8 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_0_0v (by simp) n729_0_0t8
private theorem n729_0_0j9 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_0_0v (by simp) n729_0_0t9
private theorem n729_1_0j5 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨49,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_1_0v (by simp) n729_1_0t5
private theorem n729_1_0j6 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨49,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes24) n729_1_0v (fun _ => activeSpan24) n729_1_0t6
private theorem n729_1_1j6 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨49,400,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes24) n729_1_1v (fun _ => activeSpan24) n729_1_1t6
private theorem n729_2_2j5 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨49,400,by decide,by decide⟩ : ℚ) (⟨851,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_2_2v (by simp) n729_2_2t5
private theorem n729_2_3j5 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨851,6912,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n729_2_3v (by simp) n729_2_3t5
private theorem n729_1_1j5 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨49,400,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n729_2_2j5 n729_2_3j5
private theorem n729_0_0j5 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n729_1_0j5 n729_1_1j5
private theorem n729_0_0j6 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n729_1_0j6 n729_1_1j6
private theorem n729_0_0j4 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion31.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue729_valid endpointValue730_valid endpointPass729_4
private theorem n729_0_0j10 : SpanFeatureComponent (atomOwner ⟨729,by decide⟩) 24 (⟨131,1080,by decide,by decide⟩ : ℚ) (⟨167,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion252.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue729_valid endpointValue730_valid endpointPass729_10
theorem atomReplay729 : Numerics.SpanFeatureBounds (atomOwner ⟨729,by decide⟩) (atomSpan ⟨729,by decide⟩) (atomLeft ⟨729,by decide⟩) (atomRight ⟨729,by decide⟩) := by
  have hs : atomSpan ⟨729,by decide⟩ = 24 := by decide +kernel
  have hl : atomLeft ⟨729,by decide⟩ = (⟨131,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨729,by decide⟩ = (⟨167,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n729_0_0j0
  · exact n729_0_0j1
  · exact n729_0_0j2
  · exact n729_0_0j3
  · exact n729_0_0j4
  · exact n729_0_0j5
  · exact n729_0_0j6
  · exact n729_0_0j7
  · exact n729_0_0j8
  · exact n729_0_0j9
  · exact n729_0_0j10
private theorem n730_0_0j0 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_0_0v (by simp) n730_0_0t0
private theorem n730_0_0j1 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_0_0v (by simp) n730_0_0t1
private theorem n730_0_0j2 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_0_0v (by simp) n730_0_0t2
private theorem n730_0_0j3 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_0_0v (by simp) n730_0_0t3
private theorem n730_0_0j7 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_0_0v (by simp) n730_0_0t7
private theorem n730_0_0j8 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_0_0v (by simp) n730_0_0t8
private theorem n730_0_0j9 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_0_0v (by simp) n730_0_0t9
private theorem n730_1_0j5 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨673,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_1_0v (by simp) n730_1_0t5
private theorem n730_1_0j6 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨673,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes24) n730_1_0v (fun _ => activeSpan24) n730_1_0t6
private theorem n730_2_2j5 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨673,5400,by decide,by decide⟩ : ℚ) (⟨21583,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_2_2v (by simp) n730_2_2t5
private theorem n730_2_2j6 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨673,5400,by decide,by decide⟩ : ℚ) (⟨21583,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes24) n730_2_2v (fun _ => activeSpan24) n730_2_2t6
private theorem n730_2_3j5 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨21583,172800,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n730_2_3v (by simp) n730_2_3t5
private theorem n730_2_3j6 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨21583,172800,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes24) n730_2_3v (fun _ => activeSpan24) n730_2_3t6
private theorem n730_1_1j5 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨673,5400,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n730_2_2j5 n730_2_3j5
private theorem n730_1_1j6 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨673,5400,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n730_2_2j6 n730_2_3j6
private theorem n730_0_0j5 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n730_1_0j5 n730_1_1j5
private theorem n730_0_0j6 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n730_1_0j6 n730_1_1j6
private theorem n730_0_0j4 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion31.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue730_valid endpointValue731_valid endpointPass730_4
private theorem n730_0_0j10 : SpanFeatureComponent (atomOwner ⟨730,by decide⟩) 24 (⟨167,1350,by decide,by decide⟩ : ℚ) (⟨1,8,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion252.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue730_valid endpointValue731_valid endpointPass730_10
theorem atomReplay730 : Numerics.SpanFeatureBounds (atomOwner ⟨730,by decide⟩) (atomSpan ⟨730,by decide⟩) (atomLeft ⟨730,by decide⟩) (atomRight ⟨730,by decide⟩) := by
  have hs : atomSpan ⟨730,by decide⟩ = 24 := by decide +kernel
  have hl : atomLeft ⟨730,by decide⟩ = (⟨167,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨730,by decide⟩ = (⟨1,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n730_0_0j0
  · exact n730_0_0j1
  · exact n730_0_0j2
  · exact n730_0_0j3
  · exact n730_0_0j4
  · exact n730_0_0j5
  · exact n730_0_0j6
  · exact n730_0_0j7
  · exact n730_0_0j8
  · exact n730_0_0j9
  · exact n730_0_0j10
private theorem n731_0_0j0 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_0_0v (by simp) n731_0_0t0
private theorem n731_0_0j1 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_0_0v (by simp) n731_0_0t1
private theorem n731_0_0j2 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_0_0v (by simp) n731_0_0t2
private theorem n731_0_0j3 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_0_0v (by simp) n731_0_0t3
private theorem n731_0_0j7 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_0_0v (by simp) n731_0_0t7
private theorem n731_0_0j8 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_0_0v (by simp) n731_0_0t8
private theorem n731_0_0j9 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_0_0v (by simp) n731_0_0t9
private theorem n731_1_0j5 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨677,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_1_0v (by simp) n731_1_0t5
private theorem n731_1_0j6 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨677,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes25) n731_1_0v (fun _ => activeSpan25) n731_1_0t6
private theorem n731_1_1j6 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨677,5400,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes25) n731_1_1v (fun _ => activeSpan25) n731_1_1t6
private theorem n731_2_2j5 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨677,5400,by decide,by decide⟩ : ℚ) (⟨161,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_2_2v (by simp) n731_2_2t5
private theorem n731_2_3j5 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨161,1280,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n731_2_3v (by simp) n731_2_3t5
private theorem n731_1_1j5 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨677,5400,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n731_2_2j5 n731_2_3j5
private theorem n731_0_0j5 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n731_1_0j5 n731_1_1j5
private theorem n731_0_0j6 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n731_1_0j6 n731_1_1j6
private theorem n731_0_0j4 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion32.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue731_valid endpointValue732_valid endpointPass731_4
private theorem n731_0_0j10 : SpanFeatureComponent (atomOwner ⟨731,by decide⟩) 25 (⟨1,8,by decide,by decide⟩ : ℚ) (⟨341,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion253.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue731_valid endpointValue732_valid endpointPass731_10
theorem atomReplay731 : Numerics.SpanFeatureBounds (atomOwner ⟨731,by decide⟩) (atomSpan ⟨731,by decide⟩) (atomLeft ⟨731,by decide⟩) (atomRight ⟨731,by decide⟩) := by
  have hs : atomSpan ⟨731,by decide⟩ = 25 := by decide +kernel
  have hl : atomLeft ⟨731,by decide⟩ = (⟨1,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨731,by decide⟩ = (⟨341,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n731_0_0j0
  · exact n731_0_0j1
  · exact n731_0_0j2
  · exact n731_0_0j3
  · exact n731_0_0j4
  · exact n731_0_0j5
  · exact n731_0_0j6
  · exact n731_0_0j7
  · exact n731_0_0j8
  · exact n731_0_0j9
  · exact n731_0_0j10
private theorem n732_0_0j0 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_0_0v (by simp) n732_0_0t0
private theorem n732_0_0j1 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_0_0v (by simp) n732_0_0t1
private theorem n732_0_0j2 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_0_0v (by simp) n732_0_0t2
private theorem n732_0_0j3 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_0_0v (by simp) n732_0_0t3
private theorem n732_0_0j7 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_0_0v (by simp) n732_0_0t7
private theorem n732_0_0j8 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_0_0v (by simp) n732_0_0t8
private theorem n732_0_0j9 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_0_0v (by simp) n732_0_0t9
private theorem n732_1_0j5 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨51,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_1_0v (by simp) n732_1_0t5
private theorem n732_1_0j6 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨51,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes25) n732_1_0v (fun _ => activeSpan25) n732_1_0t6
private theorem n732_1_1j6 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨51,400,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes25) n732_1_1v (fun _ => activeSpan25) n732_1_1t6
private theorem n732_2_2j5 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨51,400,by decide,by decide⟩ : ℚ) (⟨22139,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_2_2v (by simp) n732_2_2t5
private theorem n732_2_3j5 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨22139,172800,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n732_2_3v (by simp) n732_2_3t5
private theorem n732_1_1j5 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨51,400,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n732_2_2j5 n732_2_3j5
private theorem n732_0_0j5 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n732_1_0j5 n732_1_1j5
private theorem n732_0_0j6 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n732_1_0j6 n732_1_1j6
private theorem n732_0_0j4 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion32.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue732_valid endpointValue733_valid endpointPass732_4
private theorem n732_0_0j10 : SpanFeatureComponent (atomOwner ⟨732,by decide⟩) 25 (⟨341,2700,by decide,by decide⟩ : ℚ) (⟨139,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion253.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue732_valid endpointValue733_valid endpointPass732_10
theorem atomReplay732 : Numerics.SpanFeatureBounds (atomOwner ⟨732,by decide⟩) (atomSpan ⟨732,by decide⟩) (atomLeft ⟨732,by decide⟩) (atomRight ⟨732,by decide⟩) := by
  have hs : atomSpan ⟨732,by decide⟩ = 25 := by decide +kernel
  have hl : atomLeft ⟨732,by decide⟩ = (⟨341,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨732,by decide⟩ = (⟨139,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n732_0_0j0
  · exact n732_0_0j1
  · exact n732_0_0j2
  · exact n732_0_0j3
  · exact n732_0_0j4
  · exact n732_0_0j5
  · exact n732_0_0j6
  · exact n732_0_0j7
  · exact n732_0_0j8
  · exact n732_0_0j9
  · exact n732_0_0j10
private theorem n733_0_0j0 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_0_0v (by simp) n733_0_0t0
private theorem n733_0_0j1 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_0_0v (by simp) n733_0_0t1
private theorem n733_0_0j2 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_0_0v (by simp) n733_0_0t2
private theorem n733_0_0j3 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_0_0v (by simp) n733_0_0t3
private theorem n733_0_0j7 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_0_0v (by simp) n733_0_0t7
private theorem n733_0_0j8 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_0_0v (by simp) n733_0_0t8
private theorem n733_0_0j9 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_0_0v (by simp) n733_0_0t9
private theorem n733_1_0j5 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨7,54,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_1_0v (by simp) n733_1_0t5
private theorem n733_1_0j6 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨7,54,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes25) n733_1_0v (fun _ => activeSpan25) n733_1_0t6
private theorem n733_1_1j6 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨7,54,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes25) n733_1_1v (fun _ => activeSpan25) n733_1_1t6
private theorem n733_2_2j5 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨7,54,by decide,by decide⟩ : ℚ) (⟨22447,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_2_2v (by simp) n733_2_2t5
private theorem n733_2_3j5 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨22447,172800,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n733_2_3v (by simp) n733_2_3t5
private theorem n733_1_1j5 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨7,54,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n733_2_2j5 n733_2_3j5
private theorem n733_0_0j5 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n733_1_0j5 n733_1_1j5
private theorem n733_0_0j6 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n733_1_0j6 n733_1_1j6
private theorem n733_0_0j4 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion32.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue733_valid endpointValue734_valid endpointPass733_4
private theorem n733_0_0j10 : SpanFeatureComponent (atomOwner ⟨733,by decide⟩) 25 (⟨139,1080,by decide,by decide⟩ : ℚ) (⟨13,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion253.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue733_valid endpointValue734_valid endpointPass733_10
theorem atomReplay733 : Numerics.SpanFeatureBounds (atomOwner ⟨733,by decide⟩) (atomSpan ⟨733,by decide⟩) (atomLeft ⟨733,by decide⟩) (atomRight ⟨733,by decide⟩) := by
  have hs : atomSpan ⟨733,by decide⟩ = 25 := by decide +kernel
  have hl : atomLeft ⟨733,by decide⟩ = (⟨139,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨733,by decide⟩ = (⟨13,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n733_0_0j0
  · exact n733_0_0j1
  · exact n733_0_0j2
  · exact n733_0_0j3
  · exact n733_0_0j4
  · exact n733_0_0j5
  · exact n733_0_0j6
  · exact n733_0_0j7
  · exact n733_0_0j8
  · exact n733_0_0j9
  · exact n733_0_0j10
private theorem n734_0_0j0 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_0_0v (by simp) n734_0_0t0
private theorem n734_0_0j1 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_0_0v (by simp) n734_0_0t1
private theorem n734_0_0j2 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_0_0v (by simp) n734_0_0t2
private theorem n734_0_0j3 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_0_0v (by simp) n734_0_0t3
private theorem n734_0_0j7 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_0_0v (by simp) n734_0_0t7
private theorem n734_0_0j8 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_0_0v (by simp) n734_0_0t8
private theorem n734_0_0j9 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_0_0v (by simp) n734_0_0t9
private theorem n734_1_0j5 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨88,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_1_0v (by simp) n734_1_0t5
private theorem n734_1_0j6 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨88,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes26) n734_1_0v (fun _ => activeSpan26) n734_1_0t6
private theorem n734_1_1j6 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨88,675,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes26) n734_1_1v (fun _ => activeSpan26) n734_1_1t6
private theorem n734_2_2j5 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨88,675,by decide,by decide⟩ : ℚ) (⟨837,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_2_2v (by simp) n734_2_2t5
private theorem n734_2_3j5 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨837,6400,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n734_2_3v (by simp) n734_2_3t5
private theorem n734_1_1j5 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨88,675,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n734_2_2j5 n734_2_3j5
private theorem n734_0_0j5 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n734_1_0j5 n734_1_1j5
private theorem n734_0_0j6 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n734_1_0j6 n734_1_1j6
private theorem n734_0_0j4 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion33.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue734_valid endpointValue735_valid endpointPass734_4
private theorem n734_0_0j10 : SpanFeatureComponent (atomOwner ⟨734,by decide⟩) 26 (⟨13,100,by decide,by decide⟩ : ℚ) (⟨709,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion254.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue734_valid endpointValue735_valid endpointPass734_10
theorem atomReplay734 : Numerics.SpanFeatureBounds (atomOwner ⟨734,by decide⟩) (atomSpan ⟨734,by decide⟩) (atomLeft ⟨734,by decide⟩) (atomRight ⟨734,by decide⟩) := by
  have hs : atomSpan ⟨734,by decide⟩ = 26 := by decide +kernel
  have hl : atomLeft ⟨734,by decide⟩ = (⟨13,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨734,by decide⟩ = (⟨709,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n734_0_0j0
  · exact n734_0_0j1
  · exact n734_0_0j2
  · exact n734_0_0j3
  · exact n734_0_0j4
  · exact n734_0_0j5
  · exact n734_0_0j6
  · exact n734_0_0j7
  · exact n734_0_0j8
  · exact n734_0_0j9
  · exact n734_0_0j10
private theorem n735_0_0j0 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_0_0v (by simp) n735_0_0t0
private theorem n735_0_0j1 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_0_0v (by simp) n735_0_0t1
private theorem n735_0_0j2 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_0_0v (by simp) n735_0_0t2
private theorem n735_0_0j3 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_0_0v (by simp) n735_0_0t3
private theorem n735_0_0j7 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_0_0v (by simp) n735_0_0t7
private theorem n735_0_0j8 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_0_0v (by simp) n735_0_0t8
private theorem n735_0_0j9 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_0_0v (by simp) n735_0_0t9
private theorem n735_1_0j5 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨53,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_1_0v (by simp) n735_1_0t5
private theorem n735_1_0j6 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨53,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes26) n735_1_0v (fun _ => activeSpan26) n735_1_0t6
private theorem n735_1_1j6 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨53,400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes26) n735_1_1v (fun _ => activeSpan26) n735_1_1t6
private theorem n735_2_2j5 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨53,400,by decide,by decide⟩ : ℚ) (⟨23003,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_2_2v (by simp) n735_2_2t5
private theorem n735_2_3j5 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨23003,172800,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n735_2_3v (by simp) n735_2_3t5
private theorem n735_1_1j5 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨53,400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n735_2_2j5 n735_2_3j5
private theorem n735_0_0j5 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n735_1_0j5 n735_1_1j5
private theorem n735_0_0j6 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n735_1_0j6 n735_1_1j6
private theorem n735_0_0j4 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion33.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue735_valid endpointValue736_valid endpointPass735_4
private theorem n735_0_0j10 : SpanFeatureComponent (atomOwner ⟨735,by decide⟩) 26 (⟨709,5400,by decide,by decide⟩ : ℚ) (⟨361,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion254.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue735_valid endpointValue736_valid endpointPass735_10
theorem atomReplay735 : Numerics.SpanFeatureBounds (atomOwner ⟨735,by decide⟩) (atomSpan ⟨735,by decide⟩) (atomLeft ⟨735,by decide⟩) (atomRight ⟨735,by decide⟩) := by
  have hs : atomSpan ⟨735,by decide⟩ = 26 := by decide +kernel
  have hl : atomLeft ⟨735,by decide⟩ = (⟨709,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨735,by decide⟩ = (⟨361,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n735_0_0j0
  · exact n735_0_0j1
  · exact n735_0_0j2
  · exact n735_0_0j3
  · exact n735_0_0j4
  · exact n735_0_0j5
  · exact n735_0_0j6
  · exact n735_0_0j7
  · exact n735_0_0j8
  · exact n735_0_0j9
  · exact n735_0_0j10

theorem replayPart22 : CoversIndices AtomReplayed 704 736 := by
  refine coversIndices_of_fin (P := AtomReplayed) 704 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay704
  · intro h
    exact atomReplay705
  · intro h
    exact atomReplay706
  · intro h
    exact atomReplay707
  · intro h
    exact atomReplay708
  · intro h
    exact atomReplay709
  · intro h
    exact atomReplay710
  · intro h
    exact atomReplay711
  · intro h
    exact atomReplay712
  · intro h
    exact atomReplay713
  · intro h
    exact atomReplay714
  · intro h
    exact atomReplay715
  · intro h
    exact atomReplay716
  · intro h
    exact atomReplay717
  · intro h
    exact atomReplay718
  · intro h
    exact atomReplay719
  · intro h
    exact atomReplay720
  · intro h
    exact atomReplay721
  · intro h
    exact atomReplay722
  · intro h
    exact atomReplay723
  · intro h
    exact atomReplay724
  · intro h
    exact atomReplay725
  · intro h
    exact atomReplay726
  · intro h
    exact atomReplay727
  · intro h
    exact atomReplay728
  · intro h
    exact atomReplay729
  · intro h
    exact atomReplay730
  · intro h
    exact atomReplay731
  · intro h
    exact atomReplay732
  · intro h
    exact atomReplay733
  · intro h
    exact atomReplay734
  · intro h
    exact atomReplay735
end Frankl.CertificateFeature
