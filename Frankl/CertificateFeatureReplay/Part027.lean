import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part027
import Frankl.CertificateFeatureReplay.Part025
import Frankl.CertificateActiveSets.Part019
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part010
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n864_0_0j0 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t0
private theorem n864_0_0j1 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t1
private theorem n864_0_0j2 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t2
private theorem n864_0_0j3 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t3
private theorem n864_0_0j5 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t5
private theorem n864_0_0j6 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n864_0_0v (fun _ => activeSpan77) n864_0_0t6
private theorem n864_0_0j7 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t7
private theorem n864_0_0j8 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t8
private theorem n864_0_0j9 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n864_0_0v (by simp) n864_0_0t9
private theorem n864_0_0j4 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue864_valid endpointValue865_valid endpointPass864_4
private theorem n864_0_0j10 : SpanFeatureComponent (atomOwner ⟨864,by decide⟩) 77 (⟨2081,5400,by decide,by decide⟩ : ℚ) (⟨2469,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue864_valid endpointValue865_valid endpointPass864_10
theorem atomReplay864 : Numerics.SpanFeatureBounds (atomOwner ⟨864,by decide⟩) (atomSpan ⟨864,by decide⟩) (atomLeft ⟨864,by decide⟩) (atomRight ⟨864,by decide⟩) := by
  have hs : atomSpan ⟨864,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨864,by decide⟩ = (⟨2081,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨864,by decide⟩ = (⟨2469,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n864_0_0j0
  · exact n864_0_0j1
  · exact n864_0_0j2
  · exact n864_0_0j3
  · exact n864_0_0j4
  · exact n864_0_0j5
  · exact n864_0_0j6
  · exact n864_0_0j7
  · exact n864_0_0j8
  · exact n864_0_0j9
  · exact n864_0_0j10
private theorem n865_0_0j0 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t0
private theorem n865_0_0j1 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t1
private theorem n865_0_0j2 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t2
private theorem n865_0_0j3 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t3
private theorem n865_0_0j5 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t5
private theorem n865_0_0j6 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n865_0_0v (fun _ => activeSpan77) n865_0_0t6
private theorem n865_0_0j7 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t7
private theorem n865_0_0j8 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t8
private theorem n865_0_0j9 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n865_0_0v (by simp) n865_0_0t9
private theorem n865_0_0j4 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue865_valid endpointValue866_valid endpointPass865_4
private theorem n865_0_0j10 : SpanFeatureComponent (atomOwner ⟨865,by decide⟩) 77 (⟨2469,6400,by decide,by decide⟩ : ℚ) (⟨1043,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue865_valid endpointValue866_valid endpointPass865_10
theorem atomReplay865 : Numerics.SpanFeatureBounds (atomOwner ⟨865,by decide⟩) (atomSpan ⟨865,by decide⟩) (atomLeft ⟨865,by decide⟩) (atomRight ⟨865,by decide⟩) := by
  have hs : atomSpan ⟨865,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨865,by decide⟩ = (⟨2469,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨865,by decide⟩ = (⟨1043,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n865_0_0j0
  · exact n865_0_0j1
  · exact n865_0_0j2
  · exact n865_0_0j3
  · exact n865_0_0j4
  · exact n865_0_0j5
  · exact n865_0_0j6
  · exact n865_0_0j7
  · exact n865_0_0j8
  · exact n865_0_0j9
  · exact n865_0_0j10
private theorem n866_0_0j0 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_0_0v (by simp) n866_0_0t0
private theorem n866_0_0j1 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_0_0v (by simp) n866_0_0t1
private theorem n866_0_0j2 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_0_0v (by simp) n866_0_0t2
private theorem n866_0_0j3 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_0_0v (by simp) n866_0_0t3
private theorem n866_0_0j6 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n866_0_0v (fun _ => activeSpan77) n866_0_0t6
private theorem n866_0_0j7 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_0_0v (by simp) n866_0_0t7
private theorem n866_0_0j8 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_0_0v (by simp) n866_0_0t8
private theorem n866_0_0j9 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_0_0v (by simp) n866_0_0t9
private theorem n866_1_0j5 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨19793,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_1_0v (by simp) n866_1_0t5
private theorem n866_1_1j5 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨19793,51200,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n866_1_1v (by simp) n866_1_1t5
private theorem n866_0_0j5 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n866_1_0j5 n866_1_1j5
private theorem n866_0_0j4 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue866_valid endpointValue867_valid endpointPass866_4
private theorem n866_0_0j10 : SpanFeatureComponent (atomOwner ⟨866,by decide⟩) 77 (⟨1043,2700,by decide,by decide⟩ : ℚ) (⟨66853,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue866_valid endpointValue867_valid endpointPass866_10
theorem atomReplay866 : Numerics.SpanFeatureBounds (atomOwner ⟨866,by decide⟩) (atomSpan ⟨866,by decide⟩) (atomLeft ⟨866,by decide⟩) (atomRight ⟨866,by decide⟩) := by
  have hs : atomSpan ⟨866,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨866,by decide⟩ = (⟨1043,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨866,by decide⟩ = (⟨66853,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n866_0_0j0
  · exact n866_0_0j1
  · exact n866_0_0j2
  · exact n866_0_0j3
  · exact n866_0_0j4
  · exact n866_0_0j5
  · exact n866_0_0j6
  · exact n866_0_0j7
  · exact n866_0_0j8
  · exact n866_0_0j9
  · exact n866_0_0j10
private theorem n867_0_0j0 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_0_0v (by simp) n867_0_0t0
private theorem n867_0_0j1 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_0_0v (by simp) n867_0_0t1
private theorem n867_0_0j2 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_0_0v (by simp) n867_0_0t2
private theorem n867_0_0j3 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_0_0v (by simp) n867_0_0t3
private theorem n867_0_0j6 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n867_0_0v (fun _ => activeSpan77) n867_0_0t6
private theorem n867_0_0j7 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_0_0v (by simp) n867_0_0t7
private theorem n867_0_0j8 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_0_0v (by simp) n867_0_0t8
private theorem n867_0_0j9 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_0_0v (by simp) n867_0_0t9
private theorem n867_1_0j5 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨535249,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_1_0v (by simp) n867_1_0t5
private theorem n867_1_1j5 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨535249,1382400,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n867_1_1v (by simp) n867_1_1t5
private theorem n867_0_0j5 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n867_1_0j5 n867_1_1j5
private theorem n867_0_0j4 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue867_valid endpointValue868_valid endpointPass867_4
private theorem n867_0_0j10 : SpanFeatureComponent (atomOwner ⟨867,by decide⟩) 77 (⟨66853,172800,by decide,by decide⟩ : ℚ) (⟨31,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue867_valid endpointValue868_valid endpointPass867_10
theorem atomReplay867 : Numerics.SpanFeatureBounds (atomOwner ⟨867,by decide⟩) (atomSpan ⟨867,by decide⟩) (atomLeft ⟨867,by decide⟩) (atomRight ⟨867,by decide⟩) := by
  have hs : atomSpan ⟨867,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨867,by decide⟩ = (⟨66853,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨867,by decide⟩ = (⟨31,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n867_0_0j0
  · exact n867_0_0j1
  · exact n867_0_0j2
  · exact n867_0_0j3
  · exact n867_0_0j4
  · exact n867_0_0j5
  · exact n867_0_0j6
  · exact n867_0_0j7
  · exact n867_0_0j8
  · exact n867_0_0j9
  · exact n867_0_0j10
private theorem n868_0_0j0 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_0_0v (by simp) n868_0_0t0
private theorem n868_0_0j1 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_0_0v (by simp) n868_0_0t1
private theorem n868_0_0j2 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_0_0v (by simp) n868_0_0t2
private theorem n868_0_0j3 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_0_0v (by simp) n868_0_0t3
private theorem n868_0_0j6 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n868_0_0v (fun _ => activeSpan77) n868_0_0t6
private theorem n868_0_0j7 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_0_0v (by simp) n868_0_0t7
private theorem n868_0_0j8 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_0_0v (by simp) n868_0_0t8
private theorem n868_0_0j9 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_0_0v (by simp) n868_0_0t9
private theorem n868_1_0j5 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨536111,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_1_0v (by simp) n868_1_0t5
private theorem n868_1_1j5 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨536111,1382400,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n868_1_1v (by simp) n868_1_1t5
private theorem n868_0_0j5 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n868_1_0j5 n868_1_1j5
private theorem n868_0_0j4 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue868_valid endpointValue869_valid endpointPass868_4
private theorem n868_0_0j10 : SpanFeatureComponent (atomOwner ⟨868,by decide⟩) 77 (⟨31,80,by decide,by decide⟩ : ℚ) (⟨67067,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue868_valid endpointValue869_valid endpointPass868_10
theorem atomReplay868 : Numerics.SpanFeatureBounds (atomOwner ⟨868,by decide⟩) (atomSpan ⟨868,by decide⟩) (atomLeft ⟨868,by decide⟩) (atomRight ⟨868,by decide⟩) := by
  have hs : atomSpan ⟨868,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨868,by decide⟩ = (⟨31,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨868,by decide⟩ = (⟨67067,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n868_0_0j0
  · exact n868_0_0j1
  · exact n868_0_0j2
  · exact n868_0_0j3
  · exact n868_0_0j4
  · exact n868_0_0j5
  · exact n868_0_0j6
  · exact n868_0_0j7
  · exact n868_0_0j8
  · exact n868_0_0j9
  · exact n868_0_0j10
private theorem n869_0_0j0 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_0_0v (by simp) n869_0_0t0
private theorem n869_0_0j1 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_0_0v (by simp) n869_0_0t1
private theorem n869_0_0j2 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_0_0v (by simp) n869_0_0t2
private theorem n869_0_0j3 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_0_0v (by simp) n869_0_0t3
private theorem n869_0_0j6 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n869_0_0v (fun _ => activeSpan77) n869_0_0t6
private theorem n869_0_0j7 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_0_0v (by simp) n869_0_0t7
private theorem n869_0_0j8 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_0_0v (by simp) n869_0_0t8
private theorem n869_0_0j9 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_0_0v (by simp) n869_0_0t9
private theorem n869_1_0j5 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨19887,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_1_0v (by simp) n869_1_0t5
private theorem n869_1_1j5 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨19887,51200,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n869_1_1v (by simp) n869_1_1t5
private theorem n869_0_0j5 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n869_1_0j5 n869_1_1j5
private theorem n869_0_0j4 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue869_valid endpointValue870_valid endpointPass869_4
private theorem n869_0_0j10 : SpanFeatureComponent (atomOwner ⟨869,by decide⟩) 77 (⟨67067,172800,by decide,by decide⟩ : ℚ) (⟨2099,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue869_valid endpointValue870_valid endpointPass869_10
theorem atomReplay869 : Numerics.SpanFeatureBounds (atomOwner ⟨869,by decide⟩) (atomSpan ⟨869,by decide⟩) (atomLeft ⟨869,by decide⟩) (atomRight ⟨869,by decide⟩) := by
  have hs : atomSpan ⟨869,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨869,by decide⟩ = (⟨67067,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨869,by decide⟩ = (⟨2099,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n869_0_0j0
  · exact n869_0_0j1
  · exact n869_0_0j2
  · exact n869_0_0j3
  · exact n869_0_0j4
  · exact n869_0_0j5
  · exact n869_0_0j6
  · exact n869_0_0j7
  · exact n869_0_0j8
  · exact n869_0_0j9
  · exact n869_0_0j10
private theorem n870_0_0j0 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_0_0v (by simp) n870_0_0t0
private theorem n870_0_0j1 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_0_0v (by simp) n870_0_0t1
private theorem n870_0_0j2 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_0_0v (by simp) n870_0_0t2
private theorem n870_0_0j3 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_0_0v (by simp) n870_0_0t3
private theorem n870_0_0j6 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n870_0_0v (fun _ => activeSpan77) n870_0_0t6
private theorem n870_0_0j7 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_0_0v (by simp) n870_0_0t7
private theorem n870_0_0j8 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_0_0v (by simp) n870_0_0t8
private theorem n870_0_0j9 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_0_0v (by simp) n870_0_0t9
private theorem n870_1_0j5 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨107543,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_1_0v (by simp) n870_1_0t5
private theorem n870_1_1j5 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨107543,276480,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n870_1_1v (by simp) n870_1_1t5
private theorem n870_0_0j5 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n870_1_0j5 n870_1_1j5
private theorem n870_0_0j4 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue870_valid endpointValue871_valid endpointPass870_4
private theorem n870_0_0j10 : SpanFeatureComponent (atomOwner ⟨870,by decide⟩) 77 (⟨2099,5400,by decide,by decide⟩ : ℚ) (⟨2491,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue870_valid endpointValue871_valid endpointPass870_10
theorem atomReplay870 : Numerics.SpanFeatureBounds (atomOwner ⟨870,by decide⟩) (atomSpan ⟨870,by decide⟩) (atomLeft ⟨870,by decide⟩) (atomRight ⟨870,by decide⟩) := by
  have hs : atomSpan ⟨870,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨870,by decide⟩ = (⟨2099,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨870,by decide⟩ = (⟨2491,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n870_0_0j0
  · exact n870_0_0j1
  · exact n870_0_0j2
  · exact n870_0_0j3
  · exact n870_0_0j4
  · exact n870_0_0j5
  · exact n870_0_0j6
  · exact n870_0_0j7
  · exact n870_0_0j8
  · exact n870_0_0j9
  · exact n870_0_0j10
private theorem n871_0_0j0 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t0
private theorem n871_0_0j1 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t1
private theorem n871_0_0j2 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t2
private theorem n871_0_0j3 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t3
private theorem n871_0_0j5 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t5
private theorem n871_0_0j6 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n871_0_0v (fun _ => activeSpan77) n871_0_0t6
private theorem n871_0_0j7 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t7
private theorem n871_0_0j8 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t8
private theorem n871_0_0j9 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n871_0_0v (by simp) n871_0_0t9
private theorem n871_0_0j4 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue871_valid endpointValue872_valid endpointPass871_4
private theorem n871_0_0j10 : SpanFeatureComponent (atomOwner ⟨871,by decide⟩) 77 (⟨2491,6400,by decide,by decide⟩ : ℚ) (⟨263,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue871_valid endpointValue872_valid endpointPass871_10
theorem atomReplay871 : Numerics.SpanFeatureBounds (atomOwner ⟨871,by decide⟩) (atomSpan ⟨871,by decide⟩) (atomLeft ⟨871,by decide⟩) (atomRight ⟨871,by decide⟩) := by
  have hs : atomSpan ⟨871,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨871,by decide⟩ = (⟨2491,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨871,by decide⟩ = (⟨263,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n871_0_0j0
  · exact n871_0_0j1
  · exact n871_0_0j2
  · exact n871_0_0j3
  · exact n871_0_0j4
  · exact n871_0_0j5
  · exact n871_0_0j6
  · exact n871_0_0j7
  · exact n871_0_0j8
  · exact n871_0_0j9
  · exact n871_0_0j10
private theorem n872_0_0j0 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t0
private theorem n872_0_0j1 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t1
private theorem n872_0_0j2 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t2
private theorem n872_0_0j3 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t3
private theorem n872_0_0j5 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t5
private theorem n872_0_0j6 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n872_0_0v (fun _ => activeSpan77) n872_0_0t6
private theorem n872_0_0j7 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t7
private theorem n872_0_0j8 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t8
private theorem n872_0_0j9 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n872_0_0v (by simp) n872_0_0t9
private theorem n872_0_0j4 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue872_valid endpointValue873_valid endpointPass872_4
private theorem n872_0_0j10 : SpanFeatureComponent (atomOwner ⟨872,by decide⟩) 77 (⟨263,675,by decide,by decide⟩ : ℚ) (⟨39,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue872_valid endpointValue873_valid endpointPass872_10
theorem atomReplay872 : Numerics.SpanFeatureBounds (atomOwner ⟨872,by decide⟩) (atomSpan ⟨872,by decide⟩) (atomLeft ⟨872,by decide⟩) (atomRight ⟨872,by decide⟩) := by
  have hs : atomSpan ⟨872,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨872,by decide⟩ = (⟨263,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨872,by decide⟩ = (⟨39,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n872_0_0j0
  · exact n872_0_0j1
  · exact n872_0_0j2
  · exact n872_0_0j3
  · exact n872_0_0j4
  · exact n872_0_0j5
  · exact n872_0_0j6
  · exact n872_0_0j7
  · exact n872_0_0j8
  · exact n872_0_0j9
  · exact n872_0_0j10
private theorem n873_0_0j0 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_0_0v (by simp) n873_0_0t0
private theorem n873_0_0j1 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_0_0v (by simp) n873_0_0t1
private theorem n873_0_0j2 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_0_0v (by simp) n873_0_0t2
private theorem n873_0_0j3 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_0_0v (by simp) n873_0_0t3
private theorem n873_0_0j7 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_0_0v (by simp) n873_0_0t7
private theorem n873_0_0j8 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_0_0v (by simp) n873_0_0t8
private theorem n873_0_0j9 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_0_0v (by simp) n873_0_0t9
private theorem n873_1_0j5 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨67409,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_1_0v (by simp) n873_1_0t5
private theorem n873_1_0j6 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨67409,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n873_1_0v (fun _ => activeSpan78) n873_1_0t6
private theorem n873_1_1j5 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨67409,172800,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n873_1_1v (by simp) n873_1_1t5
private theorem n873_1_1j6 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨67409,172800,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n873_1_1v (fun _ => activeSpan78) n873_1_1t6
private theorem n873_0_0j5 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n873_1_0j5 n873_1_1j5
private theorem n873_0_0j6 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n873_1_0j6 n873_1_1j6
private theorem n873_0_0j4 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue873_valid endpointValue874_valid endpointPass873_4
private theorem n873_0_0j10 : SpanFeatureComponent (atomOwner ⟨873,by decide⟩) 78 (⟨39,100,by decide,by decide⟩ : ℚ) (⟨527,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue873_valid endpointValue874_valid endpointPass873_10
theorem atomReplay873 : Numerics.SpanFeatureBounds (atomOwner ⟨873,by decide⟩) (atomSpan ⟨873,by decide⟩) (atomLeft ⟨873,by decide⟩) (atomRight ⟨873,by decide⟩) := by
  have hs : atomSpan ⟨873,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨873,by decide⟩ = (⟨39,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨873,by decide⟩ = (⟨527,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n873_0_0j0
  · exact n873_0_0j1
  · exact n873_0_0j2
  · exact n873_0_0j3
  · exact n873_0_0j4
  · exact n873_0_0j5
  · exact n873_0_0j6
  · exact n873_0_0j7
  · exact n873_0_0j8
  · exact n873_0_0j9
  · exact n873_0_0j10
private theorem n874_0_0j0 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_0_0v (by simp) n874_0_0t0
private theorem n874_0_0j1 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_0_0v (by simp) n874_0_0t1
private theorem n874_0_0j2 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_0_0v (by simp) n874_0_0t2
private theorem n874_0_0j3 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_0_0v (by simp) n874_0_0t3
private theorem n874_0_0j6 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n874_0_0v (fun _ => activeSpan78) n874_0_0t6
private theorem n874_0_0j7 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_0_0v (by simp) n874_0_0t7
private theorem n874_0_0j8 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_0_0v (by simp) n874_0_0t8
private theorem n874_0_0j9 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_0_0v (by simp) n874_0_0t9
private theorem n874_1_0j5 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨539911,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_1_0v (by simp) n874_1_0t5
private theorem n874_1_1j5 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨539911,1382400,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n874_1_1v (by simp) n874_1_1t5
private theorem n874_0_0j5 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n874_1_0j5 n874_1_1j5
private theorem n874_0_0j4 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue874_valid endpointValue875_valid endpointPass874_4
private theorem n874_0_0j10 : SpanFeatureComponent (atomOwner ⟨874,by decide⟩) 78 (⟨527,1350,by decide,by decide⟩ : ℚ) (⟨2501,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue874_valid endpointValue875_valid endpointPass874_10
theorem atomReplay874 : Numerics.SpanFeatureBounds (atomOwner ⟨874,by decide⟩) (atomSpan ⟨874,by decide⟩) (atomLeft ⟨874,by decide⟩) (atomRight ⟨874,by decide⟩) := by
  have hs : atomSpan ⟨874,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨874,by decide⟩ = (⟨527,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨874,by decide⟩ = (⟨2501,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n874_0_0j0
  · exact n874_0_0j1
  · exact n874_0_0j2
  · exact n874_0_0j3
  · exact n874_0_0j4
  · exact n874_0_0j5
  · exact n874_0_0j6
  · exact n874_0_0j7
  · exact n874_0_0j8
  · exact n874_0_0j9
  · exact n874_0_0j10
private theorem n875_0_0j0 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_0_0v (by simp) n875_0_0t0
private theorem n875_0_0j1 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_0_0v (by simp) n875_0_0t1
private theorem n875_0_0j2 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_0_0v (by simp) n875_0_0t2
private theorem n875_0_0j3 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_0_0v (by simp) n875_0_0t3
private theorem n875_0_0j6 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n875_0_0v (fun _ => activeSpan78) n875_0_0t6
private theorem n875_0_0j7 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_0_0v (by simp) n875_0_0t7
private theorem n875_0_0j8 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_0_0v (by simp) n875_0_0t8
private theorem n875_0_0j9 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_0_0v (by simp) n875_0_0t9
private theorem n875_1_0j5 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨540557,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_1_0v (by simp) n875_1_0t5
private theorem n875_1_1j5 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨540557,1382400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n875_1_1v (by simp) n875_1_1t5
private theorem n875_0_0j5 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n875_1_0j5 n875_1_1j5
private theorem n875_0_0j4 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue875_valid endpointValue876_valid endpointPass875_4
private theorem n875_0_0j10 : SpanFeatureComponent (atomOwner ⟨875,by decide⟩) 78 (⟨2501,6400,by decide,by decide⟩ : ℚ) (⟨2113,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue875_valid endpointValue876_valid endpointPass875_10
theorem atomReplay875 : Numerics.SpanFeatureBounds (atomOwner ⟨875,by decide⟩) (atomSpan ⟨875,by decide⟩) (atomLeft ⟨875,by decide⟩) (atomRight ⟨875,by decide⟩) := by
  have hs : atomSpan ⟨875,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨875,by decide⟩ = (⟨2501,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨875,by decide⟩ = (⟨2113,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n875_0_0j0
  · exact n875_0_0j1
  · exact n875_0_0j2
  · exact n875_0_0j3
  · exact n875_0_0j4
  · exact n875_0_0j5
  · exact n875_0_0j6
  · exact n875_0_0j7
  · exact n875_0_0j8
  · exact n875_0_0j9
  · exact n875_0_0j10
private theorem n876_0_0j0 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t0
private theorem n876_0_0j1 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t1
private theorem n876_0_0j2 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t2
private theorem n876_0_0j3 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t3
private theorem n876_0_0j5 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t5
private theorem n876_0_0j6 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n876_0_0v (fun _ => activeSpan78) n876_0_0t6
private theorem n876_0_0j7 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t7
private theorem n876_0_0j8 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t8
private theorem n876_0_0j9 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n876_0_0v (by simp) n876_0_0t9
private theorem n876_0_0j4 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue876_valid endpointValue877_valid endpointPass876_4
private theorem n876_0_0j10 : SpanFeatureComponent (atomOwner ⟨876,by decide⟩) 78 (⟨2113,5400,by decide,by decide⟩ : ℚ) (⟨20049,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue876_valid endpointValue877_valid endpointPass876_10
theorem atomReplay876 : Numerics.SpanFeatureBounds (atomOwner ⟨876,by decide⟩) (atomSpan ⟨876,by decide⟩) (atomLeft ⟨876,by decide⟩) (atomRight ⟨876,by decide⟩) := by
  have hs : atomSpan ⟨876,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨876,by decide⟩ = (⟨2113,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨876,by decide⟩ = (⟨20049,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n876_0_0j0
  · exact n876_0_0j1
  · exact n876_0_0j2
  · exact n876_0_0j3
  · exact n876_0_0j4
  · exact n876_0_0j5
  · exact n876_0_0j6
  · exact n876_0_0j7
  · exact n876_0_0j8
  · exact n876_0_0j9
  · exact n876_0_0j10
private theorem n877_0_0j0 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t0
private theorem n877_0_0j1 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t1
private theorem n877_0_0j2 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t2
private theorem n877_0_0j3 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t3
private theorem n877_0_0j5 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t5
private theorem n877_0_0j6 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n877_0_0v (fun _ => activeSpan78) n877_0_0t6
private theorem n877_0_0j7 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t7
private theorem n877_0_0j8 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t8
private theorem n877_0_0j9 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n877_0_0v (by simp) n877_0_0t9
private theorem n877_0_0j4 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue877_valid endpointValue878_valid endpointPass877_4
private theorem n877_0_0j10 : SpanFeatureComponent (atomOwner ⟨877,by decide⟩) 78 (⟨20049,51200,by decide,by decide⟩ : ℚ) (⟨67717,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue877_valid endpointValue878_valid endpointPass877_10
theorem atomReplay877 : Numerics.SpanFeatureBounds (atomOwner ⟨877,by decide⟩) (atomSpan ⟨877,by decide⟩) (atomLeft ⟨877,by decide⟩) (atomRight ⟨877,by decide⟩) := by
  have hs : atomSpan ⟨877,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨877,by decide⟩ = (⟨20049,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨877,by decide⟩ = (⟨67717,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n877_0_0j0
  · exact n877_0_0j1
  · exact n877_0_0j2
  · exact n877_0_0j3
  · exact n877_0_0j4
  · exact n877_0_0j5
  · exact n877_0_0j6
  · exact n877_0_0j7
  · exact n877_0_0j8
  · exact n877_0_0j9
  · exact n877_0_0j10
private theorem n878_0_0j0 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t0
private theorem n878_0_0j1 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t1
private theorem n878_0_0j2 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t2
private theorem n878_0_0j3 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t3
private theorem n878_0_0j5 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t5
private theorem n878_0_0j6 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n878_0_0v (fun _ => activeSpan78) n878_0_0t6
private theorem n878_0_0j7 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t7
private theorem n878_0_0j8 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t8
private theorem n878_0_0j9 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n878_0_0v (by simp) n878_0_0t9
private theorem n878_0_0j4 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue878_valid endpointValue879_valid endpointPass878_4
private theorem n878_0_0j10 : SpanFeatureComponent (atomOwner ⟨878,by decide⟩) 78 (⟨67717,172800,by decide,by decide⟩ : ℚ) (⟨542161,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue878_valid endpointValue879_valid endpointPass878_10
theorem atomReplay878 : Numerics.SpanFeatureBounds (atomOwner ⟨878,by decide⟩) (atomSpan ⟨878,by decide⟩) (atomLeft ⟨878,by decide⟩) (atomRight ⟨878,by decide⟩) := by
  have hs : atomSpan ⟨878,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨878,by decide⟩ = (⟨67717,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨878,by decide⟩ = (⟨542161,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n878_0_0j0
  · exact n878_0_0j1
  · exact n878_0_0j2
  · exact n878_0_0j3
  · exact n878_0_0j4
  · exact n878_0_0j5
  · exact n878_0_0j6
  · exact n878_0_0j7
  · exact n878_0_0j8
  · exact n878_0_0j9
  · exact n878_0_0j10
private theorem n879_0_0j0 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t0
private theorem n879_0_0j1 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t1
private theorem n879_0_0j2 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t2
private theorem n879_0_0j3 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t3
private theorem n879_0_0j5 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t5
private theorem n879_0_0j6 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n879_0_0v (fun _ => activeSpan78) n879_0_0t6
private theorem n879_0_0j7 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t7
private theorem n879_0_0j8 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t8
private theorem n879_0_0j9 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n879_0_0v (by simp) n879_0_0t9
private theorem n879_0_0j4 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue879_valid endpointValue880_valid endpointPass879_4
private theorem n879_0_0j10 : SpanFeatureComponent (atomOwner ⟨879,by decide⟩) 78 (⟨542161,1382400,by decide,by decide⟩ : ℚ) (⟨157,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue879_valid endpointValue880_valid endpointPass879_10
theorem atomReplay879 : Numerics.SpanFeatureBounds (atomOwner ⟨879,by decide⟩) (atomSpan ⟨879,by decide⟩) (atomLeft ⟨879,by decide⟩) (atomRight ⟨879,by decide⟩) := by
  have hs : atomSpan ⟨879,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨879,by decide⟩ = (⟨542161,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨879,by decide⟩ = (⟨157,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n879_0_0j0
  · exact n879_0_0j1
  · exact n879_0_0j2
  · exact n879_0_0j3
  · exact n879_0_0j4
  · exact n879_0_0j5
  · exact n879_0_0j6
  · exact n879_0_0j7
  · exact n879_0_0j8
  · exact n879_0_0j9
  · exact n879_0_0j10
private theorem n880_0_0j0 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t0
private theorem n880_0_0j1 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t1
private theorem n880_0_0j2 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t2
private theorem n880_0_0j3 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t3
private theorem n880_0_0j5 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t5
private theorem n880_0_0j6 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n880_0_0v (fun _ => activeSpan78) n880_0_0t6
private theorem n880_0_0j7 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t7
private theorem n880_0_0j8 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t8
private theorem n880_0_0j9 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n880_0_0v (by simp) n880_0_0t9
private theorem n880_0_0j4 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue880_valid endpointValue881_valid endpointPass880_4
private theorem n880_0_0j10 : SpanFeatureComponent (atomOwner ⟨880,by decide⟩) 78 (⟨157,400,by decide,by decide⟩ : ℚ) (⟨543023,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue880_valid endpointValue881_valid endpointPass880_10
theorem atomReplay880 : Numerics.SpanFeatureBounds (atomOwner ⟨880,by decide⟩) (atomSpan ⟨880,by decide⟩) (atomLeft ⟨880,by decide⟩) (atomRight ⟨880,by decide⟩) := by
  have hs : atomSpan ⟨880,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨880,by decide⟩ = (⟨157,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨880,by decide⟩ = (⟨543023,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n880_0_0j0
  · exact n880_0_0j1
  · exact n880_0_0j2
  · exact n880_0_0j3
  · exact n880_0_0j4
  · exact n880_0_0j5
  · exact n880_0_0j6
  · exact n880_0_0j7
  · exact n880_0_0j8
  · exact n880_0_0j9
  · exact n880_0_0j10
private theorem n881_0_0j0 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t0
private theorem n881_0_0j1 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t1
private theorem n881_0_0j2 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t2
private theorem n881_0_0j3 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t3
private theorem n881_0_0j5 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t5
private theorem n881_0_0j6 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n881_0_0v (fun _ => activeSpan78) n881_0_0t6
private theorem n881_0_0j7 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t7
private theorem n881_0_0j8 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t8
private theorem n881_0_0j9 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n881_0_0v (by simp) n881_0_0t9
private theorem n881_0_0j4 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue881_valid endpointValue882_valid endpointPass881_4
private theorem n881_0_0j10 : SpanFeatureComponent (atomOwner ⟨881,by decide⟩) 78 (⟨543023,1382400,by decide,by decide⟩ : ℚ) (⟨67931,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue881_valid endpointValue882_valid endpointPass881_10
theorem atomReplay881 : Numerics.SpanFeatureBounds (atomOwner ⟨881,by decide⟩) (atomSpan ⟨881,by decide⟩) (atomLeft ⟨881,by decide⟩) (atomRight ⟨881,by decide⟩) := by
  have hs : atomSpan ⟨881,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨881,by decide⟩ = (⟨543023,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨881,by decide⟩ = (⟨67931,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n881_0_0j0
  · exact n881_0_0j1
  · exact n881_0_0j2
  · exact n881_0_0j3
  · exact n881_0_0j4
  · exact n881_0_0j5
  · exact n881_0_0j6
  · exact n881_0_0j7
  · exact n881_0_0j8
  · exact n881_0_0j9
  · exact n881_0_0j10
private theorem n882_0_0j0 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t0
private theorem n882_0_0j1 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t1
private theorem n882_0_0j2 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t2
private theorem n882_0_0j3 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t3
private theorem n882_0_0j5 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t5
private theorem n882_0_0j6 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n882_0_0v (fun _ => activeSpan78) n882_0_0t6
private theorem n882_0_0j7 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t7
private theorem n882_0_0j8 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t8
private theorem n882_0_0j9 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n882_0_0v (by simp) n882_0_0t9
private theorem n882_0_0j4 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue882_valid endpointValue883_valid endpointPass882_4
private theorem n882_0_0j10 : SpanFeatureComponent (atomOwner ⟨882,by decide⟩) 78 (⟨67931,172800,by decide,by decide⟩ : ℚ) (⟨20143,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue882_valid endpointValue883_valid endpointPass882_10
theorem atomReplay882 : Numerics.SpanFeatureBounds (atomOwner ⟨882,by decide⟩) (atomSpan ⟨882,by decide⟩) (atomLeft ⟨882,by decide⟩) (atomRight ⟨882,by decide⟩) := by
  have hs : atomSpan ⟨882,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨882,by decide⟩ = (⟨67931,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨882,by decide⟩ = (⟨20143,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n882_0_0j0
  · exact n882_0_0j1
  · exact n882_0_0j2
  · exact n882_0_0j3
  · exact n882_0_0j4
  · exact n882_0_0j5
  · exact n882_0_0j6
  · exact n882_0_0j7
  · exact n882_0_0j8
  · exact n882_0_0j9
  · exact n882_0_0j10
private theorem n883_0_0j0 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t0
private theorem n883_0_0j1 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t1
private theorem n883_0_0j2 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t2
private theorem n883_0_0j3 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t3
private theorem n883_0_0j5 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t5
private theorem n883_0_0j6 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n883_0_0v (fun _ => activeSpan78) n883_0_0t6
private theorem n883_0_0j7 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t7
private theorem n883_0_0j8 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t8
private theorem n883_0_0j9 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n883_0_0v (by simp) n883_0_0t9
private theorem n883_0_0j4 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue883_valid endpointValue884_valid endpointPass883_4
private theorem n883_0_0j10 : SpanFeatureComponent (atomOwner ⟨883,by decide⟩) 78 (⟨20143,51200,by decide,by decide⟩ : ℚ) (⟨1063,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue883_valid endpointValue884_valid endpointPass883_10
theorem atomReplay883 : Numerics.SpanFeatureBounds (atomOwner ⟨883,by decide⟩) (atomSpan ⟨883,by decide⟩) (atomLeft ⟨883,by decide⟩) (atomRight ⟨883,by decide⟩) := by
  have hs : atomSpan ⟨883,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨883,by decide⟩ = (⟨20143,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨883,by decide⟩ = (⟨1063,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n883_0_0j0
  · exact n883_0_0j1
  · exact n883_0_0j2
  · exact n883_0_0j3
  · exact n883_0_0j4
  · exact n883_0_0j5
  · exact n883_0_0j6
  · exact n883_0_0j7
  · exact n883_0_0j8
  · exact n883_0_0j9
  · exact n883_0_0j10
private theorem n884_0_0j0 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t0
private theorem n884_0_0j1 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t1
private theorem n884_0_0j2 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t2
private theorem n884_0_0j3 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t3
private theorem n884_0_0j5 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t5
private theorem n884_0_0j6 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n884_0_0v (fun _ => activeSpan78) n884_0_0t6
private theorem n884_0_0j7 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t7
private theorem n884_0_0j8 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t8
private theorem n884_0_0j9 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n884_0_0v (by simp) n884_0_0t9
private theorem n884_0_0j4 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue884_valid endpointValue885_valid endpointPass884_4
private theorem n884_0_0j10 : SpanFeatureComponent (atomOwner ⟨884,by decide⟩) 78 (⟨1063,2700,by decide,by decide⟩ : ℚ) (⟨544627,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue884_valid endpointValue885_valid endpointPass884_10
theorem atomReplay884 : Numerics.SpanFeatureBounds (atomOwner ⟨884,by decide⟩) (atomSpan ⟨884,by decide⟩) (atomLeft ⟨884,by decide⟩) (atomRight ⟨884,by decide⟩) := by
  have hs : atomSpan ⟨884,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨884,by decide⟩ = (⟨1063,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨884,by decide⟩ = (⟨544627,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n884_0_0j0
  · exact n884_0_0j1
  · exact n884_0_0j2
  · exact n884_0_0j3
  · exact n884_0_0j4
  · exact n884_0_0j5
  · exact n884_0_0j6
  · exact n884_0_0j7
  · exact n884_0_0j8
  · exact n884_0_0j9
  · exact n884_0_0j10
private theorem n885_0_0j0 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t0
private theorem n885_0_0j1 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t1
private theorem n885_0_0j2 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t2
private theorem n885_0_0j3 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t3
private theorem n885_0_0j5 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t5
private theorem n885_0_0j6 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n885_0_0v (fun _ => activeSpan78) n885_0_0t6
private theorem n885_0_0j7 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t7
private theorem n885_0_0j8 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t8
private theorem n885_0_0j9 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n885_0_0v (by simp) n885_0_0t9
private theorem n885_0_0j4 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue885_valid endpointValue886_valid endpointPass885_4
private theorem n885_0_0j10 : SpanFeatureComponent (atomOwner ⟨885,by decide⟩) 78 (⟨544627,1382400,by decide,by decide⟩ : ℚ) (⟨2523,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue885_valid endpointValue886_valid endpointPass885_10
theorem atomReplay885 : Numerics.SpanFeatureBounds (atomOwner ⟨885,by decide⟩) (atomSpan ⟨885,by decide⟩) (atomLeft ⟨885,by decide⟩) (atomRight ⟨885,by decide⟩) := by
  have hs : atomSpan ⟨885,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨885,by decide⟩ = (⟨544627,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨885,by decide⟩ = (⟨2523,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n885_0_0j0
  · exact n885_0_0j1
  · exact n885_0_0j2
  · exact n885_0_0j3
  · exact n885_0_0j4
  · exact n885_0_0j5
  · exact n885_0_0j6
  · exact n885_0_0j7
  · exact n885_0_0j8
  · exact n885_0_0j9
  · exact n885_0_0j10
private theorem n886_0_0j0 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t0
private theorem n886_0_0j1 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t1
private theorem n886_0_0j2 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t2
private theorem n886_0_0j3 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t3
private theorem n886_0_0j5 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t5
private theorem n886_0_0j6 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n886_0_0v (fun _ => activeSpan78) n886_0_0t6
private theorem n886_0_0j7 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t7
private theorem n886_0_0j8 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t8
private theorem n886_0_0j9 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n886_0_0v (by simp) n886_0_0t9
private theorem n886_0_0j4 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue886_valid endpointValue887_valid endpointPass886_4
private theorem n886_0_0j10 : SpanFeatureComponent (atomOwner ⟨886,by decide⟩) 78 (⟨2523,6400,by decide,by decide⟩ : ℚ) (⟨545273,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue886_valid endpointValue887_valid endpointPass886_10
theorem atomReplay886 : Numerics.SpanFeatureBounds (atomOwner ⟨886,by decide⟩) (atomSpan ⟨886,by decide⟩) (atomLeft ⟨886,by decide⟩) (atomRight ⟨886,by decide⟩) := by
  have hs : atomSpan ⟨886,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨886,by decide⟩ = (⟨2523,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨886,by decide⟩ = (⟨545273,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n886_0_0j0
  · exact n886_0_0j1
  · exact n886_0_0j2
  · exact n886_0_0j3
  · exact n886_0_0j4
  · exact n886_0_0j5
  · exact n886_0_0j6
  · exact n886_0_0j7
  · exact n886_0_0j8
  · exact n886_0_0j9
  · exact n886_0_0j10
private theorem n887_0_0j0 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t0
private theorem n887_0_0j1 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t1
private theorem n887_0_0j2 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t2
private theorem n887_0_0j3 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t3
private theorem n887_0_0j5 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t5
private theorem n887_0_0j6 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n887_0_0v (fun _ => activeSpan78) n887_0_0t6
private theorem n887_0_0j7 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t7
private theorem n887_0_0j8 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t8
private theorem n887_0_0j9 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n887_0_0v (by simp) n887_0_0t9
private theorem n887_0_0j4 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue887_valid endpointValue888_valid endpointPass887_4
private theorem n887_0_0j10 : SpanFeatureComponent (atomOwner ⟨887,by decide⟩) 78 (⟨545273,1382400,by decide,by decide⟩ : ℚ) (⟨2131,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue887_valid endpointValue888_valid endpointPass887_10
theorem atomReplay887 : Numerics.SpanFeatureBounds (atomOwner ⟨887,by decide⟩) (atomSpan ⟨887,by decide⟩) (atomLeft ⟨887,by decide⟩) (atomRight ⟨887,by decide⟩) := by
  have hs : atomSpan ⟨887,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨887,by decide⟩ = (⟨545273,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨887,by decide⟩ = (⟨2131,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n887_0_0j0
  · exact n887_0_0j1
  · exact n887_0_0j2
  · exact n887_0_0j3
  · exact n887_0_0j4
  · exact n887_0_0j5
  · exact n887_0_0j6
  · exact n887_0_0j7
  · exact n887_0_0j8
  · exact n887_0_0j9
  · exact n887_0_0j10
private theorem n888_0_0j0 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t0
private theorem n888_0_0j1 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t1
private theorem n888_0_0j2 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t2
private theorem n888_0_0j3 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t3
private theorem n888_0_0j5 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t5
private theorem n888_0_0j6 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n888_0_0v (fun _ => activeSpan78) n888_0_0t6
private theorem n888_0_0j7 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t7
private theorem n888_0_0j8 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t8
private theorem n888_0_0j9 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n888_0_0v (by simp) n888_0_0t9
private theorem n888_0_0j4 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue888_valid endpointValue889_valid endpointPass888_4
private theorem n888_0_0j10 : SpanFeatureComponent (atomOwner ⟨888,by decide⟩) 78 (⟨2131,5400,by decide,by decide⟩ : ℚ) (⟨68239,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue888_valid endpointValue889_valid endpointPass888_10
theorem atomReplay888 : Numerics.SpanFeatureBounds (atomOwner ⟨888,by decide⟩) (atomSpan ⟨888,by decide⟩) (atomLeft ⟨888,by decide⟩) (atomRight ⟨888,by decide⟩) := by
  have hs : atomSpan ⟨888,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨888,by decide⟩ = (⟨2131,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨888,by decide⟩ = (⟨68239,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n888_0_0j0
  · exact n888_0_0j1
  · exact n888_0_0j2
  · exact n888_0_0j3
  · exact n888_0_0j4
  · exact n888_0_0j5
  · exact n888_0_0j6
  · exact n888_0_0j7
  · exact n888_0_0j8
  · exact n888_0_0j9
  · exact n888_0_0j10
private theorem n889_0_0j0 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t0
private theorem n889_0_0j1 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t1
private theorem n889_0_0j2 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t2
private theorem n889_0_0j3 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t3
private theorem n889_0_0j5 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t5
private theorem n889_0_0j6 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes78) n889_0_0v (fun _ => activeSpan78) n889_0_0t6
private theorem n889_0_0j7 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t7
private theorem n889_0_0j8 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t8
private theorem n889_0_0j9 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n889_0_0v (by simp) n889_0_0t9
private theorem n889_0_0j4 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion85.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue889_valid endpointValue890_valid endpointPass889_4
private theorem n889_0_0j10 : SpanFeatureComponent (atomOwner ⟨889,by decide⟩) 78 (⟨68239,172800,by decide,by decide⟩ : ℚ) (⟨79,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion305.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue889_valid endpointValue890_valid endpointPass889_10
theorem atomReplay889 : Numerics.SpanFeatureBounds (atomOwner ⟨889,by decide⟩) (atomSpan ⟨889,by decide⟩) (atomLeft ⟨889,by decide⟩) (atomRight ⟨889,by decide⟩) := by
  have hs : atomSpan ⟨889,by decide⟩ = 78 := by decide +kernel
  have hl : atomLeft ⟨889,by decide⟩ = (⟨68239,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨889,by decide⟩ = (⟨79,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n889_0_0j0
  · exact n889_0_0j1
  · exact n889_0_0j2
  · exact n889_0_0j3
  · exact n889_0_0j4
  · exact n889_0_0j5
  · exact n889_0_0j6
  · exact n889_0_0j7
  · exact n889_0_0j8
  · exact n889_0_0j9
  · exact n889_0_0j10
private theorem n890_0_0j0 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t0
private theorem n890_0_0j1 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t1
private theorem n890_0_0j2 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t2
private theorem n890_0_0j3 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t3
private theorem n890_0_0j5 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t5
private theorem n890_0_0j6 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n890_0_0v (fun _ => activeSpan79) n890_0_0t6
private theorem n890_0_0j7 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t7
private theorem n890_0_0j8 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t8
private theorem n890_0_0j9 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n890_0_0v (by simp) n890_0_0t9
private theorem n890_0_0j4 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue890_valid endpointValue891_valid endpointPass890_4
private theorem n890_0_0j10 : SpanFeatureComponent (atomOwner ⟨890,by decide⟩) 79 (⟨79,200,by decide,by decide⟩ : ℚ) (⟨68273,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue890_valid endpointValue891_valid endpointPass890_10
theorem atomReplay890 : Numerics.SpanFeatureBounds (atomOwner ⟨890,by decide⟩) (atomSpan ⟨890,by decide⟩) (atomLeft ⟨890,by decide⟩) (atomRight ⟨890,by decide⟩) := by
  have hs : atomSpan ⟨890,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨890,by decide⟩ = (⟨79,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨890,by decide⟩ = (⟨68273,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n890_0_0j0
  · exact n890_0_0j1
  · exact n890_0_0j2
  · exact n890_0_0j3
  · exact n890_0_0j4
  · exact n890_0_0j5
  · exact n890_0_0j6
  · exact n890_0_0j7
  · exact n890_0_0j8
  · exact n890_0_0j9
  · exact n890_0_0j10
private theorem n891_0_0j0 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t0
private theorem n891_0_0j1 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t1
private theorem n891_0_0j2 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t2
private theorem n891_0_0j3 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t3
private theorem n891_0_0j5 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t5
private theorem n891_0_0j6 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n891_0_0v (fun _ => activeSpan79) n891_0_0t6
private theorem n891_0_0j7 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t7
private theorem n891_0_0j8 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t8
private theorem n891_0_0j9 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n891_0_0v (by simp) n891_0_0t9
private theorem n891_0_0j4 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue891_valid endpointValue892_valid endpointPass891_4
private theorem n891_0_0j10 : SpanFeatureComponent (atomOwner ⟨891,by decide⟩) 79 (⟨68273,172800,by decide,by decide⟩ : ℚ) (⟨427,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue891_valid endpointValue892_valid endpointPass891_10
theorem atomReplay891 : Numerics.SpanFeatureBounds (atomOwner ⟨891,by decide⟩) (atomSpan ⟨891,by decide⟩) (atomLeft ⟨891,by decide⟩) (atomRight ⟨891,by decide⟩) := by
  have hs : atomSpan ⟨891,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨891,by decide⟩ = (⟨68273,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨891,by decide⟩ = (⟨427,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n891_0_0j0
  · exact n891_0_0j1
  · exact n891_0_0j2
  · exact n891_0_0j3
  · exact n891_0_0j4
  · exact n891_0_0j5
  · exact n891_0_0j6
  · exact n891_0_0j7
  · exact n891_0_0j8
  · exact n891_0_0j9
  · exact n891_0_0j10
private theorem n892_0_0j0 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t0
private theorem n892_0_0j1 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t1
private theorem n892_0_0j2 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t2
private theorem n892_0_0j3 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t3
private theorem n892_0_0j5 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t5
private theorem n892_0_0j6 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n892_0_0v (fun _ => activeSpan79) n892_0_0t6
private theorem n892_0_0j7 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t7
private theorem n892_0_0j8 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t8
private theorem n892_0_0j9 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n892_0_0v (by simp) n892_0_0t9
private theorem n892_0_0j4 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue892_valid endpointValue893_valid endpointPass892_4
private theorem n892_0_0j10 : SpanFeatureComponent (atomOwner ⟨892,by decide⟩) 79 (⟨427,1080,by decide,by decide⟩ : ℚ) (⟨546823,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue892_valid endpointValue893_valid endpointPass892_10
theorem atomReplay892 : Numerics.SpanFeatureBounds (atomOwner ⟨892,by decide⟩) (atomSpan ⟨892,by decide⟩) (atomLeft ⟨892,by decide⟩) (atomRight ⟨892,by decide⟩) := by
  have hs : atomSpan ⟨892,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨892,by decide⟩ = (⟨427,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨892,by decide⟩ = (⟨546823,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n892_0_0j0
  · exact n892_0_0j1
  · exact n892_0_0j2
  · exact n892_0_0j3
  · exact n892_0_0j4
  · exact n892_0_0j5
  · exact n892_0_0j6
  · exact n892_0_0j7
  · exact n892_0_0j8
  · exact n892_0_0j9
  · exact n892_0_0j10
private theorem n893_0_0j0 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t0
private theorem n893_0_0j1 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t1
private theorem n893_0_0j2 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t2
private theorem n893_0_0j3 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t3
private theorem n893_0_0j5 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t5
private theorem n893_0_0j6 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n893_0_0v (fun _ => activeSpan79) n893_0_0t6
private theorem n893_0_0j7 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t7
private theorem n893_0_0j8 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t8
private theorem n893_0_0j9 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n893_0_0v (by simp) n893_0_0t9
private theorem n893_0_0j4 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue893_valid endpointValue894_valid endpointPass893_4
private theorem n893_0_0j10 : SpanFeatureComponent (atomOwner ⟨893,by decide⟩) 79 (⟨546823,1382400,by decide,by decide⟩ : ℚ) (⟨2533,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue893_valid endpointValue894_valid endpointPass893_10
theorem atomReplay893 : Numerics.SpanFeatureBounds (atomOwner ⟨893,by decide⟩) (atomSpan ⟨893,by decide⟩) (atomLeft ⟨893,by decide⟩) (atomRight ⟨893,by decide⟩) := by
  have hs : atomSpan ⟨893,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨893,by decide⟩ = (⟨546823,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨893,by decide⟩ = (⟨2533,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n893_0_0j0
  · exact n893_0_0j1
  · exact n893_0_0j2
  · exact n893_0_0j3
  · exact n893_0_0j4
  · exact n893_0_0j5
  · exact n893_0_0j6
  · exact n893_0_0j7
  · exact n893_0_0j8
  · exact n893_0_0j9
  · exact n893_0_0j10
private theorem n894_0_0j0 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t0
private theorem n894_0_0j1 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t1
private theorem n894_0_0j2 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t2
private theorem n894_0_0j3 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t3
private theorem n894_0_0j5 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t5
private theorem n894_0_0j6 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n894_0_0v (fun _ => activeSpan79) n894_0_0t6
private theorem n894_0_0j7 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t7
private theorem n894_0_0j8 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t8
private theorem n894_0_0j9 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n894_0_0v (by simp) n894_0_0t9
private theorem n894_0_0j4 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue894_valid endpointValue895_valid endpointPass894_4
private theorem n894_0_0j10 : SpanFeatureComponent (atomOwner ⟨894,by decide⟩) 79 (⟨2533,6400,by decide,by decide⟩ : ℚ) (⟨875671,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue894_valid endpointValue895_valid endpointPass894_10
theorem atomReplay894 : Numerics.SpanFeatureBounds (atomOwner ⟨894,by decide⟩) (atomSpan ⟨894,by decide⟩) (atomLeft ⟨894,by decide⟩) (atomRight ⟨894,by decide⟩) := by
  have hs : atomSpan ⟨894,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨894,by decide⟩ = (⟨2533,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨894,by decide⟩ = (⟨875671,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n894_0_0j0
  · exact n894_0_0j1
  · exact n894_0_0j2
  · exact n894_0_0j3
  · exact n894_0_0j4
  · exact n894_0_0j5
  · exact n894_0_0j6
  · exact n894_0_0j7
  · exact n894_0_0j8
  · exact n894_0_0j9
  · exact n894_0_0j10
private theorem n895_0_0j0 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t0
private theorem n895_0_0j1 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t1
private theorem n895_0_0j2 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t2
private theorem n895_0_0j3 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t3
private theorem n895_0_0j5 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t5
private theorem n895_0_0j6 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n895_0_0v (fun _ => activeSpan79) n895_0_0t6
private theorem n895_0_0j7 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t7
private theorem n895_0_0j8 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t8
private theorem n895_0_0j9 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n895_0_0v (by simp) n895_0_0t9
private theorem n895_0_0j4 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue895_valid endpointValue896_valid endpointPass895_4
private theorem n895_0_0j10 : SpanFeatureComponent (atomOwner ⟨895,by decide⟩) 79 (⟨875671,2211840,by decide,by decide⟩ : ℚ) (⟨547469,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue895_valid endpointValue896_valid endpointPass895_10
theorem atomReplay895 : Numerics.SpanFeatureBounds (atomOwner ⟨895,by decide⟩) (atomSpan ⟨895,by decide⟩) (atomLeft ⟨895,by decide⟩) (atomRight ⟨895,by decide⟩) := by
  have hs : atomSpan ⟨895,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨895,by decide⟩ = (⟨875671,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨895,by decide⟩ = (⟨547469,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n895_0_0j0
  · exact n895_0_0j1
  · exact n895_0_0j2
  · exact n895_0_0j3
  · exact n895_0_0j4
  · exact n895_0_0j5
  · exact n895_0_0j6
  · exact n895_0_0j7
  · exact n895_0_0j8
  · exact n895_0_0j9
  · exact n895_0_0j10

theorem replayPart27 : CoversIndices AtomReplayed 864 896 := by
  refine coversIndices_of_fin (P := AtomReplayed) 864 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay864
  · intro h
    exact atomReplay865
  · intro h
    exact atomReplay866
  · intro h
    exact atomReplay867
  · intro h
    exact atomReplay868
  · intro h
    exact atomReplay869
  · intro h
    exact atomReplay870
  · intro h
    exact atomReplay871
  · intro h
    exact atomReplay872
  · intro h
    exact atomReplay873
  · intro h
    exact atomReplay874
  · intro h
    exact atomReplay875
  · intro h
    exact atomReplay876
  · intro h
    exact atomReplay877
  · intro h
    exact atomReplay878
  · intro h
    exact atomReplay879
  · intro h
    exact atomReplay880
  · intro h
    exact atomReplay881
  · intro h
    exact atomReplay882
  · intro h
    exact atomReplay883
  · intro h
    exact atomReplay884
  · intro h
    exact atomReplay885
  · intro h
    exact atomReplay886
  · intro h
    exact atomReplay887
  · intro h
    exact atomReplay888
  · intro h
    exact atomReplay889
  · intro h
    exact atomReplay890
  · intro h
    exact atomReplay891
  · intro h
    exact atomReplay892
  · intro h
    exact atomReplay893
  · intro h
    exact atomReplay894
  · intro h
    exact atomReplay895
end Frankl.CertificateFeature
