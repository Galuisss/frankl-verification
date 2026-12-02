import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part020
import Frankl.CertificateFeatureReplay.Part018
import Frankl.CertificateActiveSets.Part001
import Frankl.CertificateActiveSets.Part002
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part001
import Frankl.CertificateDerivativeRegions.Part002
import Frankl.CertificateDerivativeRegions.Part029
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n640_0_0j0 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t0
private theorem n640_0_0j1 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t1
private theorem n640_0_0j2 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t2
private theorem n640_0_0j3 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t3
private theorem n640_0_0j5 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t5
private theorem n640_0_0j6 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n640_0_0v (fun _ => activeSpan5) n640_0_0t6
private theorem n640_0_0j7 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t7
private theorem n640_0_0j8 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t8
private theorem n640_0_0j9 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n640_0_0v (by simp) n640_0_0t9
private theorem n640_0_0j4 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue640_valid endpointValue641_valid endpointPass640_4
private theorem n640_0_0j10 : SpanFeatureComponent (atomOwner ⟨640,by decide⟩) 5 (⟨187,6400,by decide,by decide⟩ : ℚ) (⟨4,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue640_valid endpointValue641_valid endpointPass640_10
theorem atomReplay640 : Numerics.SpanFeatureBounds (atomOwner ⟨640,by decide⟩) (atomSpan ⟨640,by decide⟩) (atomLeft ⟨640,by decide⟩) (atomRight ⟨640,by decide⟩) := by
  have hs : atomSpan ⟨640,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨640,by decide⟩ = (⟨187,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨640,by decide⟩ = (⟨4,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n640_0_0j0
  · exact n640_0_0j1
  · exact n640_0_0j2
  · exact n640_0_0j3
  · exact n640_0_0j4
  · exact n640_0_0j5
  · exact n640_0_0j6
  · exact n640_0_0j7
  · exact n640_0_0j8
  · exact n640_0_0j9
  · exact n640_0_0j10
private theorem n641_0_0j0 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_0_0v (by simp) n641_0_0t0
private theorem n641_0_0j1 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_0_0v (by simp) n641_0_0t1
private theorem n641_0_0j2 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_0_0v (by simp) n641_0_0t2
private theorem n641_0_0j3 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_0_0v (by simp) n641_0_0t3
private theorem n641_0_0j7 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_0_0v (by simp) n641_0_0t7
private theorem n641_0_0j8 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_0_0v (by simp) n641_0_0t8
private theorem n641_0_0j9 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_0_0v (by simp) n641_0_0t9
private theorem n641_1_0j5 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨5167,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_1_0v (by simp) n641_1_0t5
private theorem n641_1_0j6 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨5167,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n641_1_0v (fun _ => activeSpan5) n641_1_0t6
private theorem n641_1_1j6 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨5167,172800,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n641_1_1v (fun _ => activeSpan5) n641_1_1t6
private theorem n641_2_2j5 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨5167,172800,by decide,by decide⟩ : ℚ) (⟨41437,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_2_2v (by simp) n641_2_2t5
private theorem n641_2_3j5 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨41437,1382400,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n641_2_3v (by simp) n641_2_3t5
private theorem n641_1_1j5 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨5167,172800,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n641_2_2j5 n641_2_3j5
private theorem n641_0_0j5 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n641_1_0j5 n641_1_1j5
private theorem n641_0_0j6 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n641_1_0j6 n641_1_1j6
private theorem n641_0_0j4 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue641_valid endpointValue642_valid endpointPass641_4
private theorem n641_0_0j10 : SpanFeatureComponent (atomOwner ⟨641,by decide⟩) 5 (⟨4,135,by decide,by decide⟩ : ℚ) (⟨3,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue641_valid endpointValue642_valid endpointPass641_10
theorem atomReplay641 : Numerics.SpanFeatureBounds (atomOwner ⟨641,by decide⟩) (atomSpan ⟨641,by decide⟩) (atomLeft ⟨641,by decide⟩) (atomRight ⟨641,by decide⟩) := by
  have hs : atomSpan ⟨641,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨641,by decide⟩ = (⟨4,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨641,by decide⟩ = (⟨3,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n641_0_0j0
  · exact n641_0_0j1
  · exact n641_0_0j2
  · exact n641_0_0j3
  · exact n641_0_0j4
  · exact n641_0_0j5
  · exact n641_0_0j6
  · exact n641_0_0j7
  · exact n641_0_0j8
  · exact n641_0_0j9
  · exact n641_0_0j10
private theorem n642_0_0j0 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t0
private theorem n642_0_0j1 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t1
private theorem n642_0_0j2 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t2
private theorem n642_0_0j3 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t3
private theorem n642_0_0j5 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t5
private theorem n642_0_0j7 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t7
private theorem n642_0_0j8 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t8
private theorem n642_0_0j9 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n642_0_0v (by simp) n642_0_0t9
private theorem n642_1_0j6 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨5201,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n642_1_0v (fun _ => activeSpan6) n642_1_0t6
private theorem n642_1_1j6 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨5201,172800,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n642_1_1v (fun _ => activeSpan6) n642_1_1t6
private theorem n642_0_0j6 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n642_1_0j6 n642_1_1j6
private theorem n642_0_0j4 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue642_valid endpointValue643_valid endpointPass642_4
private theorem n642_0_0j10 : SpanFeatureComponent (atomOwner ⟨642,by decide⟩) 6 (⟨3,100,by decide,by decide⟩ : ℚ) (⟨41,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue642_valid endpointValue643_valid endpointPass642_10
theorem atomReplay642 : Numerics.SpanFeatureBounds (atomOwner ⟨642,by decide⟩) (atomSpan ⟨642,by decide⟩) (atomLeft ⟨642,by decide⟩) (atomRight ⟨642,by decide⟩) := by
  have hs : atomSpan ⟨642,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨642,by decide⟩ = (⟨3,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨642,by decide⟩ = (⟨41,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n642_0_0j0
  · exact n642_0_0j1
  · exact n642_0_0j2
  · exact n642_0_0j3
  · exact n642_0_0j4
  · exact n642_0_0j5
  · exact n642_0_0j6
  · exact n642_0_0j7
  · exact n642_0_0j8
  · exact n642_0_0j9
  · exact n642_0_0j10
private theorem n643_0_0j0 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t0
private theorem n643_0_0j1 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t1
private theorem n643_0_0j2 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t2
private theorem n643_0_0j3 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t3
private theorem n643_0_0j5 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t5
private theorem n643_0_0j6 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n643_0_0v (fun _ => activeSpan6) n643_0_0t6
private theorem n643_0_0j7 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t7
private theorem n643_0_0j8 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t8
private theorem n643_0_0j9 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n643_0_0v (by simp) n643_0_0t9
private theorem n643_0_0j4 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue643_valid endpointValue644_valid endpointPass643_4
private theorem n643_0_0j10 : SpanFeatureComponent (atomOwner ⟨643,by decide⟩) 6 (⟨41,1350,by decide,by decide⟩ : ℚ) (⟨197,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue643_valid endpointValue644_valid endpointPass643_10
theorem atomReplay643 : Numerics.SpanFeatureBounds (atomOwner ⟨643,by decide⟩) (atomSpan ⟨643,by decide⟩) (atomLeft ⟨643,by decide⟩) (atomRight ⟨643,by decide⟩) := by
  have hs : atomSpan ⟨643,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨643,by decide⟩ = (⟨41,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨643,by decide⟩ = (⟨197,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n643_0_0j0
  · exact n643_0_0j1
  · exact n643_0_0j2
  · exact n643_0_0j3
  · exact n643_0_0j4
  · exact n643_0_0j5
  · exact n643_0_0j6
  · exact n643_0_0j7
  · exact n643_0_0j8
  · exact n643_0_0j9
  · exact n643_0_0j10
private theorem n644_0_0j0 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t0
private theorem n644_0_0j1 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t1
private theorem n644_0_0j2 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t2
private theorem n644_0_0j3 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t3
private theorem n644_0_0j5 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t5
private theorem n644_0_0j6 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n644_0_0v (fun _ => activeSpan6) n644_0_0t6
private theorem n644_0_0j7 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t7
private theorem n644_0_0j8 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t8
private theorem n644_0_0j9 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n644_0_0v (by simp) n644_0_0t9
private theorem n644_0_0j4 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue644_valid endpointValue645_valid endpointPass644_4
private theorem n644_0_0j10 : SpanFeatureComponent (atomOwner ⟨644,by decide⟩) 6 (⟨197,6400,by decide,by decide⟩ : ℚ) (⟨169,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue644_valid endpointValue645_valid endpointPass644_10
theorem atomReplay644 : Numerics.SpanFeatureBounds (atomOwner ⟨644,by decide⟩) (atomSpan ⟨644,by decide⟩) (atomLeft ⟨644,by decide⟩) (atomRight ⟨644,by decide⟩) := by
  have hs : atomSpan ⟨644,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨644,by decide⟩ = (⟨197,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨644,by decide⟩ = (⟨169,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n644_0_0j0
  · exact n644_0_0j1
  · exact n644_0_0j2
  · exact n644_0_0j3
  · exact n644_0_0j4
  · exact n644_0_0j5
  · exact n644_0_0j6
  · exact n644_0_0j7
  · exact n644_0_0j8
  · exact n644_0_0j9
  · exact n644_0_0j10
private theorem n645_0_0j0 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t0
private theorem n645_0_0j1 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t1
private theorem n645_0_0j2 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t2
private theorem n645_0_0j3 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t3
private theorem n645_0_0j5 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t5
private theorem n645_0_0j6 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n645_0_0v (fun _ => activeSpan6) n645_0_0t6
private theorem n645_0_0j7 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t7
private theorem n645_0_0j8 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t8
private theorem n645_0_0j9 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n645_0_0v (by simp) n645_0_0t9
private theorem n645_0_0j4 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue645_valid endpointValue646_valid endpointPass645_4
private theorem n645_0_0j10 : SpanFeatureComponent (atomOwner ⟨645,by decide⟩) 6 (⟨169,5400,by decide,by decide⟩ : ℚ) (⟨5509,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue645_valid endpointValue646_valid endpointPass645_10
theorem atomReplay645 : Numerics.SpanFeatureBounds (atomOwner ⟨645,by decide⟩) (atomSpan ⟨645,by decide⟩) (atomLeft ⟨645,by decide⟩) (atomRight ⟨645,by decide⟩) := by
  have hs : atomSpan ⟨645,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨645,by decide⟩ = (⟨169,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨645,by decide⟩ = (⟨5509,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n645_0_0j0
  · exact n645_0_0j1
  · exact n645_0_0j2
  · exact n645_0_0j3
  · exact n645_0_0j4
  · exact n645_0_0j5
  · exact n645_0_0j6
  · exact n645_0_0j7
  · exact n645_0_0j8
  · exact n645_0_0j9
  · exact n645_0_0j10
private theorem n646_0_0j0 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t0
private theorem n646_0_0j1 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t1
private theorem n646_0_0j2 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t2
private theorem n646_0_0j3 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t3
private theorem n646_0_0j5 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t5
private theorem n646_0_0j6 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n646_0_0v (fun _ => activeSpan6) n646_0_0t6
private theorem n646_0_0j7 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t7
private theorem n646_0_0j8 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t8
private theorem n646_0_0j9 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n646_0_0v (by simp) n646_0_0t9
private theorem n646_0_0j4 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue646_valid endpointValue647_valid endpointPass646_4
private theorem n646_0_0j10 : SpanFeatureComponent (atomOwner ⟨646,by decide⟩) 6 (⟨5509,172800,by decide,by decide⟩ : ℚ) (⟨13,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue646_valid endpointValue647_valid endpointPass646_10
theorem atomReplay646 : Numerics.SpanFeatureBounds (atomOwner ⟨646,by decide⟩) (atomSpan ⟨646,by decide⟩) (atomLeft ⟨646,by decide⟩) (atomRight ⟨646,by decide⟩) := by
  have hs : atomSpan ⟨646,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨646,by decide⟩ = (⟨5509,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨646,by decide⟩ = (⟨13,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n646_0_0j0
  · exact n646_0_0j1
  · exact n646_0_0j2
  · exact n646_0_0j3
  · exact n646_0_0j4
  · exact n646_0_0j5
  · exact n646_0_0j6
  · exact n646_0_0j7
  · exact n646_0_0j8
  · exact n646_0_0j9
  · exact n646_0_0j10
private theorem n647_0_0j0 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t0
private theorem n647_0_0j1 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t1
private theorem n647_0_0j2 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t2
private theorem n647_0_0j3 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t3
private theorem n647_0_0j5 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t5
private theorem n647_0_0j6 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n647_0_0v (fun _ => activeSpan6) n647_0_0t6
private theorem n647_0_0j7 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t7
private theorem n647_0_0j8 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t8
private theorem n647_0_0j9 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n647_0_0v (by simp) n647_0_0t9
private theorem n647_0_0j4 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue647_valid endpointValue648_valid endpointPass647_4
private theorem n647_0_0j10 : SpanFeatureComponent (atomOwner ⟨647,by decide⟩) 6 (⟨13,400,by decide,by decide⟩ : ℚ) (⟨5723,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue647_valid endpointValue648_valid endpointPass647_10
theorem atomReplay647 : Numerics.SpanFeatureBounds (atomOwner ⟨647,by decide⟩) (atomSpan ⟨647,by decide⟩) (atomLeft ⟨647,by decide⟩) (atomRight ⟨647,by decide⟩) := by
  have hs : atomSpan ⟨647,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨647,by decide⟩ = (⟨13,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨647,by decide⟩ = (⟨5723,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n647_0_0j0
  · exact n647_0_0j1
  · exact n647_0_0j2
  · exact n647_0_0j3
  · exact n647_0_0j4
  · exact n647_0_0j5
  · exact n647_0_0j6
  · exact n647_0_0j7
  · exact n647_0_0j8
  · exact n647_0_0j9
  · exact n647_0_0j10
private theorem n648_0_0j0 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t0
private theorem n648_0_0j1 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t1
private theorem n648_0_0j2 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t2
private theorem n648_0_0j3 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t3
private theorem n648_0_0j5 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t5
private theorem n648_0_0j6 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n648_0_0v (fun _ => activeSpan6) n648_0_0t6
private theorem n648_0_0j7 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t7
private theorem n648_0_0j8 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t8
private theorem n648_0_0j9 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n648_0_0v (by simp) n648_0_0t9
private theorem n648_0_0j4 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue648_valid endpointValue649_valid endpointPass648_4
private theorem n648_0_0j10 : SpanFeatureComponent (atomOwner ⟨648,by decide⟩) 6 (⟨5723,172800,by decide,by decide⟩ : ℚ) (⟨91,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue648_valid endpointValue649_valid endpointPass648_10
theorem atomReplay648 : Numerics.SpanFeatureBounds (atomOwner ⟨648,by decide⟩) (atomSpan ⟨648,by decide⟩) (atomLeft ⟨648,by decide⟩) (atomRight ⟨648,by decide⟩) := by
  have hs : atomSpan ⟨648,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨648,by decide⟩ = (⟨5723,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨648,by decide⟩ = (⟨91,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n648_0_0j0
  · exact n648_0_0j1
  · exact n648_0_0j2
  · exact n648_0_0j3
  · exact n648_0_0j4
  · exact n648_0_0j5
  · exact n648_0_0j6
  · exact n648_0_0j7
  · exact n648_0_0j8
  · exact n648_0_0j9
  · exact n648_0_0j10
private theorem n649_0_0j0 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_0_0v (by simp) n649_0_0t0
private theorem n649_0_0j1 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_0_0v (by simp) n649_0_0t1
private theorem n649_0_0j2 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_0_0v (by simp) n649_0_0t2
private theorem n649_0_0j3 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_0_0v (by simp) n649_0_0t3
private theorem n649_0_0j6 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n649_0_0v (fun _ => activeSpan6) n649_0_0t6
private theorem n649_0_0j7 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_0_0v (by simp) n649_0_0t7
private theorem n649_0_0j8 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_0_0v (by simp) n649_0_0t8
private theorem n649_0_0j9 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_0_0v (by simp) n649_0_0t9
private theorem n649_1_0j5 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨219,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_1_0v (by simp) n649_1_0t5
private theorem n649_1_1j5 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨219,6400,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n649_1_1v (by simp) n649_1_1t5
private theorem n649_0_0j5 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n649_1_0j5 n649_1_1j5
private theorem n649_0_0j4 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue649_valid endpointValue650_valid endpointPass649_4
private theorem n649_0_0j10 : SpanFeatureComponent (atomOwner ⟨649,by decide⟩) 6 (⟨91,2700,by decide,by decide⟩ : ℚ) (⟨187,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue649_valid endpointValue650_valid endpointPass649_10
theorem atomReplay649 : Numerics.SpanFeatureBounds (atomOwner ⟨649,by decide⟩) (atomSpan ⟨649,by decide⟩) (atomLeft ⟨649,by decide⟩) (atomRight ⟨649,by decide⟩) := by
  have hs : atomSpan ⟨649,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨649,by decide⟩ = (⟨91,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨649,by decide⟩ = (⟨187,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n649_0_0j0
  · exact n649_0_0j1
  · exact n649_0_0j2
  · exact n649_0_0j3
  · exact n649_0_0j4
  · exact n649_0_0j5
  · exact n649_0_0j6
  · exact n649_0_0j7
  · exact n649_0_0j8
  · exact n649_0_0j9
  · exact n649_0_0j10
private theorem n650_0_0j0 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_0_0v (by simp) n650_0_0t0
private theorem n650_0_0j1 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_0_0v (by simp) n650_0_0t1
private theorem n650_0_0j2 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_0_0v (by simp) n650_0_0t2
private theorem n650_0_0j3 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_0_0v (by simp) n650_0_0t3
private theorem n650_0_0j7 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_0_0v (by simp) n650_0_0t7
private theorem n650_0_0j8 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_0_0v (by simp) n650_0_0t8
private theorem n650_0_0j9 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_0_0v (by simp) n650_0_0t9
private theorem n650_1_0j5 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨6031,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_1_0v (by simp) n650_1_0t5
private theorem n650_1_0j6 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨6031,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n650_1_0v (fun _ => activeSpan6) n650_1_0t6
private theorem n650_1_1j6 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨6031,172800,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes6) n650_1_1v (fun _ => activeSpan6) n650_1_1t6
private theorem n650_2_2j5 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨6031,172800,by decide,by decide⟩ : ℚ) (⟨48349,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_2_2v (by simp) n650_2_2t5
private theorem n650_2_3j5 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨48349,1382400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n650_2_3v (by simp) n650_2_3t5
private theorem n650_1_1j5 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨6031,172800,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n650_2_2j5 n650_2_3j5
private theorem n650_0_0j5 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n650_1_0j5 n650_1_1j5
private theorem n650_0_0j6 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n650_1_0j6 n650_1_1j6
private theorem n650_0_0j4 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion13.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue650_valid endpointValue651_valid endpointPass650_4
private theorem n650_0_0j10 : SpanFeatureComponent (atomOwner ⟨650,by decide⟩) 6 (⟨187,5400,by decide,by decide⟩ : ℚ) (⟨7,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion234.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue650_valid endpointValue651_valid endpointPass650_10
theorem atomReplay650 : Numerics.SpanFeatureBounds (atomOwner ⟨650,by decide⟩) (atomSpan ⟨650,by decide⟩) (atomLeft ⟨650,by decide⟩) (atomRight ⟨650,by decide⟩) := by
  have hs : atomSpan ⟨650,by decide⟩ = 6 := by decide +kernel
  have hl : atomLeft ⟨650,by decide⟩ = (⟨187,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨650,by decide⟩ = (⟨7,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n650_0_0j0
  · exact n650_0_0j1
  · exact n650_0_0j2
  · exact n650_0_0j3
  · exact n650_0_0j4
  · exact n650_0_0j5
  · exact n650_0_0j6
  · exact n650_0_0j7
  · exact n650_0_0j8
  · exact n650_0_0j9
  · exact n650_0_0j10
private theorem n651_0_0j0 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t0
private theorem n651_0_0j1 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t1
private theorem n651_0_0j2 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t2
private theorem n651_0_0j3 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t3
private theorem n651_0_0j5 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t5
private theorem n651_0_0j6 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n651_0_0v (fun _ => activeSpan7) n651_0_0t6
private theorem n651_0_0j7 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t7
private theorem n651_0_0j8 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t8
private theorem n651_0_0j9 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n651_0_0v (by simp) n651_0_0t9
private theorem n651_0_0j4 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue651_valid endpointValue652_valid endpointPass651_4
private theorem n651_0_0j10 : SpanFeatureComponent (atomOwner ⟨651,by decide⟩) 7 (⟨7,200,by decide,by decide⟩ : ℚ) (⟨191,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue651_valid endpointValue652_valid endpointPass651_10
theorem atomReplay651 : Numerics.SpanFeatureBounds (atomOwner ⟨651,by decide⟩) (atomSpan ⟨651,by decide⟩) (atomLeft ⟨651,by decide⟩) (atomRight ⟨651,by decide⟩) := by
  have hs : atomSpan ⟨651,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨651,by decide⟩ = (⟨7,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨651,by decide⟩ = (⟨191,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n651_0_0j0
  · exact n651_0_0j1
  · exact n651_0_0j2
  · exact n651_0_0j3
  · exact n651_0_0j4
  · exact n651_0_0j5
  · exact n651_0_0j6
  · exact n651_0_0j7
  · exact n651_0_0j8
  · exact n651_0_0j9
  · exact n651_0_0j10
private theorem n652_0_0j0 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_0_0v (by simp) n652_0_0t0
private theorem n652_0_0j1 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_0_0v (by simp) n652_0_0t1
private theorem n652_0_0j2 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_0_0v (by simp) n652_0_0t2
private theorem n652_0_0j3 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_0_0v (by simp) n652_0_0t3
private theorem n652_0_0j6 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n652_0_0v (fun _ => activeSpan7) n652_0_0t6
private theorem n652_0_0j7 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_0_0v (by simp) n652_0_0t7
private theorem n652_0_0j8 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_0_0v (by simp) n652_0_0t8
private theorem n652_0_0j9 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_0_0v (by simp) n652_0_0t9
private theorem n652_1_0j5 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨229,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_1_0v (by simp) n652_1_0t5
private theorem n652_1_1j5 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨229,6400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n652_1_1v (by simp) n652_1_1t5
private theorem n652_0_0j5 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n652_1_0j5 n652_1_1j5
private theorem n652_0_0j4 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue652_valid endpointValue653_valid endpointPass652_4
private theorem n652_0_0j10 : SpanFeatureComponent (atomOwner ⟨652,by decide⟩) 7 (⟨191,5400,by decide,by decide⟩ : ℚ) (⟨49,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue652_valid endpointValue653_valid endpointPass652_10
theorem atomReplay652 : Numerics.SpanFeatureBounds (atomOwner ⟨652,by decide⟩) (atomSpan ⟨652,by decide⟩) (atomLeft ⟨652,by decide⟩) (atomRight ⟨652,by decide⟩) := by
  have hs : atomSpan ⟨652,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨652,by decide⟩ = (⟨191,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨652,by decide⟩ = (⟨49,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n652_0_0j0
  · exact n652_0_0j1
  · exact n652_0_0j2
  · exact n652_0_0j3
  · exact n652_0_0j4
  · exact n652_0_0j5
  · exact n652_0_0j6
  · exact n652_0_0j7
  · exact n652_0_0j8
  · exact n652_0_0j9
  · exact n652_0_0j10
private theorem n653_0_0j0 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t0
private theorem n653_0_0j1 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t1
private theorem n653_0_0j2 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t2
private theorem n653_0_0j3 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t3
private theorem n653_0_0j5 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t5
private theorem n653_0_0j6 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n653_0_0v (fun _ => activeSpan7) n653_0_0t6
private theorem n653_0_0j7 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t7
private theorem n653_0_0j8 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t8
private theorem n653_0_0j9 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n653_0_0v (by simp) n653_0_0t9
private theorem n653_0_0j4 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue653_valid endpointValue654_valid endpointPass653_4
private theorem n653_0_0j10 : SpanFeatureComponent (atomOwner ⟨653,by decide⟩) 7 (⟨49,1350,by decide,by decide⟩ : ℚ) (⟨6373,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue653_valid endpointValue654_valid endpointPass653_10
theorem atomReplay653 : Numerics.SpanFeatureBounds (atomOwner ⟨653,by decide⟩) (atomSpan ⟨653,by decide⟩) (atomLeft ⟨653,by decide⟩) (atomRight ⟨653,by decide⟩) := by
  have hs : atomSpan ⟨653,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨653,by decide⟩ = (⟨49,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨653,by decide⟩ = (⟨6373,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n653_0_0j0
  · exact n653_0_0j1
  · exact n653_0_0j2
  · exact n653_0_0j3
  · exact n653_0_0j4
  · exact n653_0_0j5
  · exact n653_0_0j6
  · exact n653_0_0j7
  · exact n653_0_0j8
  · exact n653_0_0j9
  · exact n653_0_0j10
private theorem n654_0_0j0 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t0
private theorem n654_0_0j1 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t1
private theorem n654_0_0j2 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t2
private theorem n654_0_0j3 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t3
private theorem n654_0_0j5 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t5
private theorem n654_0_0j6 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n654_0_0v (fun _ => activeSpan7) n654_0_0t6
private theorem n654_0_0j7 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t7
private theorem n654_0_0j8 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t8
private theorem n654_0_0j9 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n654_0_0v (by simp) n654_0_0t9
private theorem n654_0_0j4 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue654_valid endpointValue655_valid endpointPass654_4
private theorem n654_0_0j10 : SpanFeatureComponent (atomOwner ⟨654,by decide⟩) 7 (⟨6373,172800,by decide,by decide⟩ : ℚ) (⟨3,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue654_valid endpointValue655_valid endpointPass654_10
theorem atomReplay654 : Numerics.SpanFeatureBounds (atomOwner ⟨654,by decide⟩) (atomSpan ⟨654,by decide⟩) (atomLeft ⟨654,by decide⟩) (atomRight ⟨654,by decide⟩) := by
  have hs : atomSpan ⟨654,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨654,by decide⟩ = (⟨6373,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨654,by decide⟩ = (⟨3,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n654_0_0j0
  · exact n654_0_0j1
  · exact n654_0_0j2
  · exact n654_0_0j3
  · exact n654_0_0j4
  · exact n654_0_0j5
  · exact n654_0_0j6
  · exact n654_0_0j7
  · exact n654_0_0j8
  · exact n654_0_0j9
  · exact n654_0_0j10
private theorem n655_0_0j0 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t0
private theorem n655_0_0j1 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t1
private theorem n655_0_0j2 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t2
private theorem n655_0_0j3 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t3
private theorem n655_0_0j5 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t5
private theorem n655_0_0j6 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n655_0_0v (fun _ => activeSpan7) n655_0_0t6
private theorem n655_0_0j7 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t7
private theorem n655_0_0j8 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t8
private theorem n655_0_0j9 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n655_0_0v (by simp) n655_0_0t9
private theorem n655_0_0j4 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue655_valid endpointValue656_valid endpointPass655_4
private theorem n655_0_0j10 : SpanFeatureComponent (atomOwner ⟨655,by decide⟩) 7 (⟨3,80,by decide,by decide⟩ : ℚ) (⟨6587,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue655_valid endpointValue656_valid endpointPass655_10
theorem atomReplay655 : Numerics.SpanFeatureBounds (atomOwner ⟨655,by decide⟩) (atomSpan ⟨655,by decide⟩) (atomLeft ⟨655,by decide⟩) (atomRight ⟨655,by decide⟩) := by
  have hs : atomSpan ⟨655,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨655,by decide⟩ = (⟨3,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨655,by decide⟩ = (⟨6587,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n655_0_0j0
  · exact n655_0_0j1
  · exact n655_0_0j2
  · exact n655_0_0j3
  · exact n655_0_0j4
  · exact n655_0_0j5
  · exact n655_0_0j6
  · exact n655_0_0j7
  · exact n655_0_0j8
  · exact n655_0_0j9
  · exact n655_0_0j10
private theorem n656_0_0j0 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t0
private theorem n656_0_0j1 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t1
private theorem n656_0_0j2 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t2
private theorem n656_0_0j3 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t3
private theorem n656_0_0j5 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t5
private theorem n656_0_0j6 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n656_0_0v (fun _ => activeSpan7) n656_0_0t6
private theorem n656_0_0j7 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t7
private theorem n656_0_0j8 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t8
private theorem n656_0_0j9 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n656_0_0v (by simp) n656_0_0t9
private theorem n656_0_0j4 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue656_valid endpointValue657_valid endpointPass656_4
private theorem n656_0_0j10 : SpanFeatureComponent (atomOwner ⟨656,by decide⟩) 7 (⟨6587,172800,by decide,by decide⟩ : ℚ) (⟨209,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue656_valid endpointValue657_valid endpointPass656_10
theorem atomReplay656 : Numerics.SpanFeatureBounds (atomOwner ⟨656,by decide⟩) (atomSpan ⟨656,by decide⟩) (atomLeft ⟨656,by decide⟩) (atomRight ⟨656,by decide⟩) := by
  have hs : atomSpan ⟨656,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨656,by decide⟩ = (⟨6587,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨656,by decide⟩ = (⟨209,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n656_0_0j0
  · exact n656_0_0j1
  · exact n656_0_0j2
  · exact n656_0_0j3
  · exact n656_0_0j4
  · exact n656_0_0j5
  · exact n656_0_0j6
  · exact n656_0_0j7
  · exact n656_0_0j8
  · exact n656_0_0j9
  · exact n656_0_0j10
private theorem n657_0_0j0 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_0_0v (by simp) n657_0_0t0
private theorem n657_0_0j1 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_0_0v (by simp) n657_0_0t1
private theorem n657_0_0j2 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_0_0v (by simp) n657_0_0t2
private theorem n657_0_0j3 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_0_0v (by simp) n657_0_0t3
private theorem n657_0_0j6 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n657_0_0v (fun _ => activeSpan7) n657_0_0t6
private theorem n657_0_0j7 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_0_0v (by simp) n657_0_0t7
private theorem n657_0_0j8 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_0_0v (by simp) n657_0_0t8
private theorem n657_0_0j9 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_0_0v (by simp) n657_0_0t9
private theorem n657_1_0j5 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨251,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_1_0v (by simp) n657_1_0t5
private theorem n657_1_1j5 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨251,6400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n657_1_1v (by simp) n657_1_1t5
private theorem n657_0_0j5 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n657_1_0j5 n657_1_1j5
private theorem n657_0_0j4 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue657_valid endpointValue658_valid endpointPass657_4
private theorem n657_0_0j10 : SpanFeatureComponent (atomOwner ⟨657,by decide⟩) 7 (⟨209,5400,by decide,by decide⟩ : ℚ) (⟨107,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue657_valid endpointValue658_valid endpointPass657_10
theorem atomReplay657 : Numerics.SpanFeatureBounds (atomOwner ⟨657,by decide⟩) (atomSpan ⟨657,by decide⟩) (atomLeft ⟨657,by decide⟩) (atomRight ⟨657,by decide⟩) := by
  have hs : atomSpan ⟨657,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨657,by decide⟩ = (⟨209,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨657,by decide⟩ = (⟨107,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n657_0_0j0
  · exact n657_0_0j1
  · exact n657_0_0j2
  · exact n657_0_0j3
  · exact n657_0_0j4
  · exact n657_0_0j5
  · exact n657_0_0j6
  · exact n657_0_0j7
  · exact n657_0_0j8
  · exact n657_0_0j9
  · exact n657_0_0j10
private theorem n658_0_0j0 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_0_0v (by simp) n658_0_0t0
private theorem n658_0_0j1 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_0_0v (by simp) n658_0_0t1
private theorem n658_0_0j2 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_0_0v (by simp) n658_0_0t2
private theorem n658_0_0j3 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_0_0v (by simp) n658_0_0t3
private theorem n658_0_0j7 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_0_0v (by simp) n658_0_0t7
private theorem n658_0_0j8 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_0_0v (by simp) n658_0_0t8
private theorem n658_0_0j9 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_0_0v (by simp) n658_0_0t9
private theorem n658_1_0j5 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1379,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_1_0v (by simp) n658_1_0t5
private theorem n658_1_0j6 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1379,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n658_1_0v (fun _ => activeSpan7) n658_1_0t6
private theorem n658_1_1j6 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨1379,34560,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes7) n658_1_1v (fun _ => activeSpan7) n658_1_1t6
private theorem n658_2_2j5 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨1379,34560,by decide,by decide⟩ : ℚ) (⟨55261,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_2_2v (by simp) n658_2_2t5
private theorem n658_2_3j5 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨55261,1382400,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n658_2_3v (by simp) n658_2_3t5
private theorem n658_1_1j5 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨1379,34560,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n658_2_2j5 n658_2_3j5
private theorem n658_0_0j5 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n658_1_0j5 n658_1_1j5
private theorem n658_0_0j6 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n658_1_0j6 n658_1_1j6
private theorem n658_0_0j4 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion14.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue658_valid endpointValue659_valid endpointPass658_4
private theorem n658_0_0j10 : SpanFeatureComponent (atomOwner ⟨658,by decide⟩) 7 (⟨107,2700,by decide,by decide⟩ : ℚ) (⟨1,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion235.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue658_valid endpointValue659_valid endpointPass658_10
theorem atomReplay658 : Numerics.SpanFeatureBounds (atomOwner ⟨658,by decide⟩) (atomSpan ⟨658,by decide⟩) (atomLeft ⟨658,by decide⟩) (atomRight ⟨658,by decide⟩) := by
  have hs : atomSpan ⟨658,by decide⟩ = 7 := by decide +kernel
  have hl : atomLeft ⟨658,by decide⟩ = (⟨107,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨658,by decide⟩ = (⟨1,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n658_0_0j0
  · exact n658_0_0j1
  · exact n658_0_0j2
  · exact n658_0_0j3
  · exact n658_0_0j4
  · exact n658_0_0j5
  · exact n658_0_0j6
  · exact n658_0_0j7
  · exact n658_0_0j8
  · exact n658_0_0j9
  · exact n658_0_0j10
private theorem n659_0_0j0 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t0
private theorem n659_0_0j1 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t1
private theorem n659_0_0j2 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t2
private theorem n659_0_0j3 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t3
private theorem n659_0_0j5 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t5
private theorem n659_0_0j6 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n659_0_0v (fun _ => activeSpan8) n659_0_0t6
private theorem n659_0_0j7 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t7
private theorem n659_0_0j8 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t8
private theorem n659_0_0j9 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n659_0_0v (by simp) n659_0_0t9
private theorem n659_0_0j4 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue659_valid endpointValue660_valid endpointPass659_4
private theorem n659_0_0j10 : SpanFeatureComponent (atomOwner ⟨659,by decide⟩) 8 (⟨1,25,by decide,by decide⟩ : ℚ) (⟨109,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue659_valid endpointValue660_valid endpointPass659_10
theorem atomReplay659 : Numerics.SpanFeatureBounds (atomOwner ⟨659,by decide⟩) (atomSpan ⟨659,by decide⟩) (atomLeft ⟨659,by decide⟩) (atomRight ⟨659,by decide⟩) := by
  have hs : atomSpan ⟨659,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨659,by decide⟩ = (⟨1,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨659,by decide⟩ = (⟨109,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n659_0_0j0
  · exact n659_0_0j1
  · exact n659_0_0j2
  · exact n659_0_0j3
  · exact n659_0_0j4
  · exact n659_0_0j5
  · exact n659_0_0j6
  · exact n659_0_0j7
  · exact n659_0_0j8
  · exact n659_0_0j9
  · exact n659_0_0j10
private theorem n660_0_0j0 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_0_0v (by simp) n660_0_0t0
private theorem n660_0_0j1 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_0_0v (by simp) n660_0_0t1
private theorem n660_0_0j2 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_0_0v (by simp) n660_0_0t2
private theorem n660_0_0j3 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_0_0v (by simp) n660_0_0t3
private theorem n660_0_0j6 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n660_0_0v (fun _ => activeSpan8) n660_0_0t6
private theorem n660_0_0j7 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_0_0v (by simp) n660_0_0t7
private theorem n660_0_0j8 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_0_0v (by simp) n660_0_0t8
private theorem n660_0_0j9 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_0_0v (by simp) n660_0_0t9
private theorem n660_1_0j5 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨261,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_1_0v (by simp) n660_1_0t5
private theorem n660_1_1j5 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨261,6400,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n660_1_1v (by simp) n660_1_1t5
private theorem n660_0_0j5 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n660_1_0j5 n660_1_1j5
private theorem n660_0_0j4 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue660_valid endpointValue661_valid endpointPass660_4
private theorem n660_0_0j10 : SpanFeatureComponent (atomOwner ⟨660,by decide⟩) 8 (⟨109,2700,by decide,by decide⟩ : ℚ) (⟨223,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue660_valid endpointValue661_valid endpointPass660_10
theorem atomReplay660 : Numerics.SpanFeatureBounds (atomOwner ⟨660,by decide⟩) (atomSpan ⟨660,by decide⟩) (atomLeft ⟨660,by decide⟩) (atomRight ⟨660,by decide⟩) := by
  have hs : atomSpan ⟨660,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨660,by decide⟩ = (⟨109,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨660,by decide⟩ = (⟨223,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n660_0_0j0
  · exact n660_0_0j1
  · exact n660_0_0j2
  · exact n660_0_0j3
  · exact n660_0_0j4
  · exact n660_0_0j5
  · exact n660_0_0j6
  · exact n660_0_0j7
  · exact n660_0_0j8
  · exact n660_0_0j9
  · exact n660_0_0j10
private theorem n661_0_0j0 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t0
private theorem n661_0_0j1 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t1
private theorem n661_0_0j2 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t2
private theorem n661_0_0j3 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t3
private theorem n661_0_0j5 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t5
private theorem n661_0_0j6 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n661_0_0v (fun _ => activeSpan8) n661_0_0t6
private theorem n661_0_0j7 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t7
private theorem n661_0_0j8 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t8
private theorem n661_0_0j9 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n661_0_0v (by simp) n661_0_0t9
private theorem n661_0_0j4 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue661_valid endpointValue662_valid endpointPass661_4
private theorem n661_0_0j10 : SpanFeatureComponent (atomOwner ⟨661,by decide⟩) 8 (⟨223,5400,by decide,by decide⟩ : ℚ) (⟨7237,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue661_valid endpointValue662_valid endpointPass661_10
theorem atomReplay661 : Numerics.SpanFeatureBounds (atomOwner ⟨661,by decide⟩) (atomSpan ⟨661,by decide⟩) (atomLeft ⟨661,by decide⟩) (atomRight ⟨661,by decide⟩) := by
  have hs : atomSpan ⟨661,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨661,by decide⟩ = (⟨223,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨661,by decide⟩ = (⟨7237,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n661_0_0j0
  · exact n661_0_0j1
  · exact n661_0_0j2
  · exact n661_0_0j3
  · exact n661_0_0j4
  · exact n661_0_0j5
  · exact n661_0_0j6
  · exact n661_0_0j7
  · exact n661_0_0j8
  · exact n661_0_0j9
  · exact n661_0_0j10
private theorem n662_0_0j0 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t0
private theorem n662_0_0j1 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t1
private theorem n662_0_0j2 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t2
private theorem n662_0_0j3 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t3
private theorem n662_0_0j5 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t5
private theorem n662_0_0j6 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n662_0_0v (fun _ => activeSpan8) n662_0_0t6
private theorem n662_0_0j7 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t7
private theorem n662_0_0j8 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t8
private theorem n662_0_0j9 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n662_0_0v (by simp) n662_0_0t9
private theorem n662_0_0j4 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue662_valid endpointValue663_valid endpointPass662_4
private theorem n662_0_0j10 : SpanFeatureComponent (atomOwner ⟨662,by decide⟩) 8 (⟨7237,172800,by decide,by decide⟩ : ℚ) (⟨17,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue662_valid endpointValue663_valid endpointPass662_10
theorem atomReplay662 : Numerics.SpanFeatureBounds (atomOwner ⟨662,by decide⟩) (atomSpan ⟨662,by decide⟩) (atomLeft ⟨662,by decide⟩) (atomRight ⟨662,by decide⟩) := by
  have hs : atomSpan ⟨662,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨662,by decide⟩ = (⟨7237,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨662,by decide⟩ = (⟨17,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n662_0_0j0
  · exact n662_0_0j1
  · exact n662_0_0j2
  · exact n662_0_0j3
  · exact n662_0_0j4
  · exact n662_0_0j5
  · exact n662_0_0j6
  · exact n662_0_0j7
  · exact n662_0_0j8
  · exact n662_0_0j9
  · exact n662_0_0j10
private theorem n663_0_0j0 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t0
private theorem n663_0_0j1 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t1
private theorem n663_0_0j2 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t2
private theorem n663_0_0j3 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t3
private theorem n663_0_0j5 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t5
private theorem n663_0_0j6 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n663_0_0v (fun _ => activeSpan8) n663_0_0t6
private theorem n663_0_0j7 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t7
private theorem n663_0_0j8 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t8
private theorem n663_0_0j9 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n663_0_0v (by simp) n663_0_0t9
private theorem n663_0_0j4 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue663_valid endpointValue664_valid endpointPass663_4
private theorem n663_0_0j10 : SpanFeatureComponent (atomOwner ⟨663,by decide⟩) 8 (⟨17,400,by decide,by decide⟩ : ℚ) (⟨7451,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue663_valid endpointValue664_valid endpointPass663_10
theorem atomReplay663 : Numerics.SpanFeatureBounds (atomOwner ⟨663,by decide⟩) (atomSpan ⟨663,by decide⟩) (atomLeft ⟨663,by decide⟩) (atomRight ⟨663,by decide⟩) := by
  have hs : atomSpan ⟨663,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨663,by decide⟩ = (⟨17,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨663,by decide⟩ = (⟨7451,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n663_0_0j0
  · exact n663_0_0j1
  · exact n663_0_0j2
  · exact n663_0_0j3
  · exact n663_0_0j4
  · exact n663_0_0j5
  · exact n663_0_0j6
  · exact n663_0_0j7
  · exact n663_0_0j8
  · exact n663_0_0j9
  · exact n663_0_0j10
private theorem n664_0_0j0 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t0
private theorem n664_0_0j1 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t1
private theorem n664_0_0j2 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t2
private theorem n664_0_0j3 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t3
private theorem n664_0_0j5 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t5
private theorem n664_0_0j6 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n664_0_0v (fun _ => activeSpan8) n664_0_0t6
private theorem n664_0_0j7 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t7
private theorem n664_0_0j8 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t8
private theorem n664_0_0j9 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n664_0_0v (by simp) n664_0_0t9
private theorem n664_0_0j4 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue664_valid endpointValue665_valid endpointPass664_4
private theorem n664_0_0j10 : SpanFeatureComponent (atomOwner ⟨664,by decide⟩) 8 (⟨7451,172800,by decide,by decide⟩ : ℚ) (⟨59,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue664_valid endpointValue665_valid endpointPass664_10
theorem atomReplay664 : Numerics.SpanFeatureBounds (atomOwner ⟨664,by decide⟩) (atomSpan ⟨664,by decide⟩) (atomLeft ⟨664,by decide⟩) (atomRight ⟨664,by decide⟩) := by
  have hs : atomSpan ⟨664,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨664,by decide⟩ = (⟨7451,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨664,by decide⟩ = (⟨59,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n664_0_0j0
  · exact n664_0_0j1
  · exact n664_0_0j2
  · exact n664_0_0j3
  · exact n664_0_0j4
  · exact n664_0_0j5
  · exact n664_0_0j6
  · exact n664_0_0j7
  · exact n664_0_0j8
  · exact n664_0_0j9
  · exact n664_0_0j10
private theorem n665_0_0j0 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_0_0v (by simp) n665_0_0t0
private theorem n665_0_0j1 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_0_0v (by simp) n665_0_0t1
private theorem n665_0_0j2 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_0_0v (by simp) n665_0_0t2
private theorem n665_0_0j3 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_0_0v (by simp) n665_0_0t3
private theorem n665_0_0j6 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n665_0_0v (fun _ => activeSpan8) n665_0_0t6
private theorem n665_0_0j7 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_0_0v (by simp) n665_0_0t7
private theorem n665_0_0j8 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_0_0v (by simp) n665_0_0t8
private theorem n665_0_0j9 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_0_0v (by simp) n665_0_0t9
private theorem n665_1_0j5 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨283,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_1_0v (by simp) n665_1_0t5
private theorem n665_1_1j5 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨283,6400,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n665_1_1v (by simp) n665_1_1t5
private theorem n665_0_0j5 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n665_1_0j5 n665_1_1j5
private theorem n665_0_0j4 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue665_valid endpointValue666_valid endpointPass665_4
private theorem n665_0_0j10 : SpanFeatureComponent (atomOwner ⟨665,by decide⟩) 8 (⟨59,1350,by decide,by decide⟩ : ℚ) (⟨241,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue665_valid endpointValue666_valid endpointPass665_10
theorem atomReplay665 : Numerics.SpanFeatureBounds (atomOwner ⟨665,by decide⟩) (atomSpan ⟨665,by decide⟩) (atomLeft ⟨665,by decide⟩) (atomRight ⟨665,by decide⟩) := by
  have hs : atomSpan ⟨665,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨665,by decide⟩ = (⟨59,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨665,by decide⟩ = (⟨241,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n665_0_0j0
  · exact n665_0_0j1
  · exact n665_0_0j2
  · exact n665_0_0j3
  · exact n665_0_0j4
  · exact n665_0_0j5
  · exact n665_0_0j6
  · exact n665_0_0j7
  · exact n665_0_0j8
  · exact n665_0_0j9
  · exact n665_0_0j10
private theorem n666_0_0j0 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_0_0v (by simp) n666_0_0t0
private theorem n666_0_0j1 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_0_0v (by simp) n666_0_0t1
private theorem n666_0_0j2 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_0_0v (by simp) n666_0_0t2
private theorem n666_0_0j3 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_0_0v (by simp) n666_0_0t3
private theorem n666_0_0j6 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes8) n666_0_0v (fun _ => activeSpan8) n666_0_0t6
private theorem n666_0_0j7 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_0_0v (by simp) n666_0_0t7
private theorem n666_0_0j8 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_0_0v (by simp) n666_0_0t8
private theorem n666_0_0j9 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_0_0v (by simp) n666_0_0t9
private theorem n666_1_0j5 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨7759,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_1_0v (by simp) n666_1_0t5
private theorem n666_1_1j5 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨7759,172800,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n666_1_1v (by simp) n666_1_1t5
private theorem n666_0_0j5 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n666_1_0j5 n666_1_1j5
private theorem n666_0_0j4 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion15.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue666_valid endpointValue667_valid endpointPass666_4
private theorem n666_0_0j10 : SpanFeatureComponent (atomOwner ⟨666,by decide⟩) 8 (⟨241,5400,by decide,by decide⟩ : ℚ) (⟨9,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion236.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue666_valid endpointValue667_valid endpointPass666_10
theorem atomReplay666 : Numerics.SpanFeatureBounds (atomOwner ⟨666,by decide⟩) (atomSpan ⟨666,by decide⟩) (atomLeft ⟨666,by decide⟩) (atomRight ⟨666,by decide⟩) := by
  have hs : atomSpan ⟨666,by decide⟩ = 8 := by decide +kernel
  have hl : atomLeft ⟨666,by decide⟩ = (⟨241,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨666,by decide⟩ = (⟨9,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n666_0_0j0
  · exact n666_0_0j1
  · exact n666_0_0j2
  · exact n666_0_0j3
  · exact n666_0_0j4
  · exact n666_0_0j5
  · exact n666_0_0j6
  · exact n666_0_0j7
  · exact n666_0_0j8
  · exact n666_0_0j9
  · exact n666_0_0j10
private theorem n667_0_0j0 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t0
private theorem n667_0_0j1 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t1
private theorem n667_0_0j2 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t2
private theorem n667_0_0j3 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t3
private theorem n667_0_0j5 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t5
private theorem n667_0_0j6 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes9) n667_0_0v (fun _ => activeSpan9) n667_0_0t6
private theorem n667_0_0j7 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t7
private theorem n667_0_0j8 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t8
private theorem n667_0_0j9 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n667_0_0v (by simp) n667_0_0t9
private theorem n667_0_0j4 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion16.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue667_valid endpointValue668_valid endpointPass667_4
private theorem n667_0_0j10 : SpanFeatureComponent (atomOwner ⟨667,by decide⟩) 9 (⟨9,200,by decide,by decide⟩ : ℚ) (⟨49,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion237.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue667_valid endpointValue668_valid endpointPass667_10
theorem atomReplay667 : Numerics.SpanFeatureBounds (atomOwner ⟨667,by decide⟩) (atomSpan ⟨667,by decide⟩) (atomLeft ⟨667,by decide⟩) (atomRight ⟨667,by decide⟩) := by
  have hs : atomSpan ⟨667,by decide⟩ = 9 := by decide +kernel
  have hl : atomLeft ⟨667,by decide⟩ = (⟨9,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨667,by decide⟩ = (⟨49,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n667_0_0j0
  · exact n667_0_0j1
  · exact n667_0_0j2
  · exact n667_0_0j3
  · exact n667_0_0j4
  · exact n667_0_0j5
  · exact n667_0_0j6
  · exact n667_0_0j7
  · exact n667_0_0j8
  · exact n667_0_0j9
  · exact n667_0_0j10
private theorem n668_0_0j0 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_0_0v (by simp) n668_0_0t0
private theorem n668_0_0j1 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_0_0v (by simp) n668_0_0t1
private theorem n668_0_0j2 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_0_0v (by simp) n668_0_0t2
private theorem n668_0_0j3 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_0_0v (by simp) n668_0_0t3
private theorem n668_0_0j6 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes9) n668_0_0v (fun _ => activeSpan9) n668_0_0t6
private theorem n668_0_0j7 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_0_0v (by simp) n668_0_0t7
private theorem n668_0_0j8 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_0_0v (by simp) n668_0_0t8
private theorem n668_0_0j9 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_0_0v (by simp) n668_0_0t9
private theorem n668_1_0j5 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨293,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_1_0v (by simp) n668_1_0t5
private theorem n668_1_1j5 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨293,6400,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n668_1_1v (by simp) n668_1_1t5
private theorem n668_0_0j5 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n668_1_0j5 n668_1_1j5
private theorem n668_0_0j4 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion16.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue668_valid endpointValue669_valid endpointPass668_4
private theorem n668_0_0j10 : SpanFeatureComponent (atomOwner ⟨668,by decide⟩) 9 (⟨49,1080,by decide,by decide⟩ : ℚ) (⟨5,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion237.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue668_valid endpointValue669_valid endpointPass668_10
theorem atomReplay668 : Numerics.SpanFeatureBounds (atomOwner ⟨668,by decide⟩) (atomSpan ⟨668,by decide⟩) (atomLeft ⟨668,by decide⟩) (atomRight ⟨668,by decide⟩) := by
  have hs : atomSpan ⟨668,by decide⟩ = 9 := by decide +kernel
  have hl : atomLeft ⟨668,by decide⟩ = (⟨49,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨668,by decide⟩ = (⟨5,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n668_0_0j0
  · exact n668_0_0j1
  · exact n668_0_0j2
  · exact n668_0_0j3
  · exact n668_0_0j4
  · exact n668_0_0j5
  · exact n668_0_0j6
  · exact n668_0_0j7
  · exact n668_0_0j8
  · exact n668_0_0j9
  · exact n668_0_0j10
private theorem n669_0_0j0 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_0_0v (by simp) n669_0_0t0
private theorem n669_0_0j1 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_0_0v (by simp) n669_0_0t1
private theorem n669_0_0j2 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_0_0v (by simp) n669_0_0t2
private theorem n669_0_0j3 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_0_0v (by simp) n669_0_0t3
private theorem n669_0_0j6 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes9) n669_0_0v (fun _ => activeSpan9) n669_0_0t6
private theorem n669_0_0j7 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_0_0v (by simp) n669_0_0t7
private theorem n669_0_0j8 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_0_0v (by simp) n669_0_0t8
private theorem n669_0_0j9 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_0_0v (by simp) n669_0_0t9
private theorem n669_1_0j5 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨8101,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_1_0v (by simp) n669_1_0t5
private theorem n669_1_1j5 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨8101,172800,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n669_1_1v (by simp) n669_1_1t5
private theorem n669_0_0j5 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n669_1_0j5 n669_1_1j5
private theorem n669_0_0j4 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion16.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue669_valid endpointValue670_valid endpointPass669_4
private theorem n669_0_0j10 : SpanFeatureComponent (atomOwner ⟨669,by decide⟩) 9 (⟨5,108,by decide,by decide⟩ : ℚ) (⟨19,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion237.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue669_valid endpointValue670_valid endpointPass669_10
theorem atomReplay669 : Numerics.SpanFeatureBounds (atomOwner ⟨669,by decide⟩) (atomSpan ⟨669,by decide⟩) (atomLeft ⟨669,by decide⟩) (atomRight ⟨669,by decide⟩) := by
  have hs : atomSpan ⟨669,by decide⟩ = 9 := by decide +kernel
  have hl : atomLeft ⟨669,by decide⟩ = (⟨5,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨669,by decide⟩ = (⟨19,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n669_0_0j0
  · exact n669_0_0j1
  · exact n669_0_0j2
  · exact n669_0_0j3
  · exact n669_0_0j4
  · exact n669_0_0j5
  · exact n669_0_0j6
  · exact n669_0_0j7
  · exact n669_0_0j8
  · exact n669_0_0j9
  · exact n669_0_0j10
private theorem n670_0_0j0 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_0_0v (by simp) n670_0_0t0
private theorem n670_0_0j1 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_0_0v (by simp) n670_0_0t1
private theorem n670_0_0j2 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_0_0v (by simp) n670_0_0t2
private theorem n670_0_0j3 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_0_0v (by simp) n670_0_0t3
private theorem n670_0_0j6 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes9) n670_0_0v (fun _ => activeSpan9) n670_0_0t6
private theorem n670_0_0j7 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_0_0v (by simp) n670_0_0t7
private theorem n670_0_0j8 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_0_0v (by simp) n670_0_0t8
private theorem n670_0_0j9 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_0_0v (by simp) n670_0_0t9
private theorem n670_1_0j5 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨1663,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_1_0v (by simp) n670_1_0t5
private theorem n670_1_1j5 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨1663,34560,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n670_1_1v (by simp) n670_1_1t5
private theorem n670_0_0j5 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n670_1_0j5 n670_1_1j5
private theorem n670_0_0j4 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion16.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue670_valid endpointValue671_valid endpointPass670_4
private theorem n670_0_0j10 : SpanFeatureComponent (atomOwner ⟨670,by decide⟩) 9 (⟨19,400,by decide,by decide⟩ : ℚ) (⟨263,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion237.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue670_valid endpointValue671_valid endpointPass670_10
theorem atomReplay670 : Numerics.SpanFeatureBounds (atomOwner ⟨670,by decide⟩) (atomSpan ⟨670,by decide⟩) (atomLeft ⟨670,by decide⟩) (atomRight ⟨670,by decide⟩) := by
  have hs : atomSpan ⟨670,by decide⟩ = 9 := by decide +kernel
  have hl : atomLeft ⟨670,by decide⟩ = (⟨19,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨670,by decide⟩ = (⟨263,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n670_0_0j0
  · exact n670_0_0j1
  · exact n670_0_0j2
  · exact n670_0_0j3
  · exact n670_0_0j4
  · exact n670_0_0j5
  · exact n670_0_0j6
  · exact n670_0_0j7
  · exact n670_0_0j8
  · exact n670_0_0j9
  · exact n670_0_0j10
private theorem n671_0_0j0 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_0_0v (by simp) n671_0_0t0
private theorem n671_0_0j1 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_0_0v (by simp) n671_0_0t1
private theorem n671_0_0j2 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_0_0v (by simp) n671_0_0t2
private theorem n671_0_0j3 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_0_0v (by simp) n671_0_0t3
private theorem n671_0_0j7 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_0_0v (by simp) n671_0_0t7
private theorem n671_0_0j8 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_0_0v (by simp) n671_0_0t8
private theorem n671_0_0j9 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_0_0v (by simp) n671_0_0t9
private theorem n671_1_0j5 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨67,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_1_0v (by simp) n671_1_0t5
private theorem n671_1_0j6 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨67,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes9) n671_1_0v (fun _ => activeSpan9) n671_1_0t6
private theorem n671_1_1j6 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨67,1350,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes9) n671_1_1v (fun _ => activeSpan9) n671_1_1t6
private theorem n671_2_2j5 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨67,1350,by decide,by decide⟩ : ℚ) (⟨8623,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_2_2v (by simp) n671_2_2t5
private theorem n671_2_3j5 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨8623,172800,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n671_2_3v (by simp) n671_2_3t5
private theorem n671_1_1j5 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨67,1350,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n671_2_2j5 n671_2_3j5
private theorem n671_0_0j5 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n671_1_0j5 n671_1_1j5
private theorem n671_0_0j6 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n671_1_0j6 n671_1_1j6
private theorem n671_0_0j4 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion16.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue671_valid endpointValue672_valid endpointPass671_4
private theorem n671_0_0j10 : SpanFeatureComponent (atomOwner ⟨671,by decide⟩) 9 (⟨263,5400,by decide,by decide⟩ : ℚ) (⟨1,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion237.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue671_valid endpointValue672_valid endpointPass671_10
theorem atomReplay671 : Numerics.SpanFeatureBounds (atomOwner ⟨671,by decide⟩) (atomSpan ⟨671,by decide⟩) (atomLeft ⟨671,by decide⟩) (atomRight ⟨671,by decide⟩) := by
  have hs : atomSpan ⟨671,by decide⟩ = 9 := by decide +kernel
  have hl : atomLeft ⟨671,by decide⟩ = (⟨263,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨671,by decide⟩ = (⟨1,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n671_0_0j0
  · exact n671_0_0j1
  · exact n671_0_0j2
  · exact n671_0_0j3
  · exact n671_0_0j4
  · exact n671_0_0j5
  · exact n671_0_0j6
  · exact n671_0_0j7
  · exact n671_0_0j8
  · exact n671_0_0j9
  · exact n671_0_0j10

theorem replayPart20 : CoversIndices AtomReplayed 640 672 := by
  refine coversIndices_of_fin (P := AtomReplayed) 640 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay640
  · intro h
    exact atomReplay641
  · intro h
    exact atomReplay642
  · intro h
    exact atomReplay643
  · intro h
    exact atomReplay644
  · intro h
    exact atomReplay645
  · intro h
    exact atomReplay646
  · intro h
    exact atomReplay647
  · intro h
    exact atomReplay648
  · intro h
    exact atomReplay649
  · intro h
    exact atomReplay650
  · intro h
    exact atomReplay651
  · intro h
    exact atomReplay652
  · intro h
    exact atomReplay653
  · intro h
    exact atomReplay654
  · intro h
    exact atomReplay655
  · intro h
    exact atomReplay656
  · intro h
    exact atomReplay657
  · intro h
    exact atomReplay658
  · intro h
    exact atomReplay659
  · intro h
    exact atomReplay660
  · intro h
    exact atomReplay661
  · intro h
    exact atomReplay662
  · intro h
    exact atomReplay663
  · intro h
    exact atomReplay664
  · intro h
    exact atomReplay665
  · intro h
    exact atomReplay666
  · intro h
    exact atomReplay667
  · intro h
    exact atomReplay668
  · intro h
    exact atomReplay669
  · intro h
    exact atomReplay670
  · intro h
    exact atomReplay671
end Frankl.CertificateFeature
