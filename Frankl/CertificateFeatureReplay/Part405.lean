import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part405
import Frankl.CertificateFeatureReplay.Part403
import Frankl.CertificateActiveSets.Part036
import Frankl.CertificateActiveSets.Part037
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part020
import Frankl.CertificateDerivativeRegions.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12960_0_0j0 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t0
private theorem n12960_0_0j1 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t1
private theorem n12960_0_0j2 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t2
private theorem n12960_0_0j3 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t3
private theorem n12960_0_0j5 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t5
private theorem n12960_0_0j6 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12960_0_0v (fun _ => activeSpan146) n12960_0_0t6
private theorem n12960_0_0j7 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t7
private theorem n12960_0_0j8 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t8
private theorem n12960_0_0j9 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12960_0_0v (by simp) n12960_0_0t9
private theorem n12960_0_0j4 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12960_valid endpointValue12961_valid endpointPass12960_4
private theorem n12960_0_0j10 : SpanFeatureComponent (atomOwner ⟨12960,by decide⟩) 146 (⟨37551,51200,by decide,by decide⟩ : ℚ) (⟨1981,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12960_valid endpointValue12961_valid endpointPass12960_10
theorem atomReplay12960 : Numerics.SpanFeatureBounds (atomOwner ⟨12960,by decide⟩) (atomSpan ⟨12960,by decide⟩) (atomLeft ⟨12960,by decide⟩) (atomRight ⟨12960,by decide⟩) := by
  have hs : atomSpan ⟨12960,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12960,by decide⟩ = (⟨37551,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12960,by decide⟩ = (⟨1981,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12960_0_0j0
  · exact n12960_0_0j1
  · exact n12960_0_0j2
  · exact n12960_0_0j3
  · exact n12960_0_0j4
  · exact n12960_0_0j5
  · exact n12960_0_0j6
  · exact n12960_0_0j7
  · exact n12960_0_0j8
  · exact n12960_0_0j9
  · exact n12960_0_0j10
private theorem n12961_0_0j0 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t0
private theorem n12961_0_0j1 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t1
private theorem n12961_0_0j2 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t2
private theorem n12961_0_0j3 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t3
private theorem n12961_0_0j5 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t5
private theorem n12961_0_0j6 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12961_0_0v (fun _ => activeSpan146) n12961_0_0t6
private theorem n12961_0_0j7 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t7
private theorem n12961_0_0j8 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t8
private theorem n12961_0_0j9 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12961_0_0v (by simp) n12961_0_0t9
private theorem n12961_0_0j4 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12961_valid endpointValue12962_valid endpointPass12961_4
private theorem n12961_0_0j10 : SpanFeatureComponent (atomOwner ⟨12961,by decide⟩) 146 (⟨1981,2700,by decide,by decide⟩ : ℚ) (⟨1014643,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12961_valid endpointValue12962_valid endpointPass12961_10
theorem atomReplay12961 : Numerics.SpanFeatureBounds (atomOwner ⟨12961,by decide⟩) (atomSpan ⟨12961,by decide⟩) (atomLeft ⟨12961,by decide⟩) (atomRight ⟨12961,by decide⟩) := by
  have hs : atomSpan ⟨12961,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12961,by decide⟩ = (⟨1981,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12961,by decide⟩ = (⟨1014643,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12961_0_0j0
  · exact n12961_0_0j1
  · exact n12961_0_0j2
  · exact n12961_0_0j3
  · exact n12961_0_0j4
  · exact n12961_0_0j5
  · exact n12961_0_0j6
  · exact n12961_0_0j7
  · exact n12961_0_0j8
  · exact n12961_0_0j9
  · exact n12961_0_0j10
private theorem n12962_0_0j0 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t0
private theorem n12962_0_0j1 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t1
private theorem n12962_0_0j2 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t2
private theorem n12962_0_0j3 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t3
private theorem n12962_0_0j5 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t5
private theorem n12962_0_0j6 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12962_0_0v (fun _ => activeSpan146) n12962_0_0t6
private theorem n12962_0_0j7 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t7
private theorem n12962_0_0j8 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t8
private theorem n12962_0_0j9 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12962_0_0v (by simp) n12962_0_0t9
private theorem n12962_0_0j4 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12962_valid endpointValue12963_valid endpointPass12962_4
private theorem n12962_0_0j10 : SpanFeatureComponent (atomOwner ⟨12962,by decide⟩) 146 (⟨1014643,1382400,by decide,by decide⟩ : ℚ) (⟨4699,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12962_valid endpointValue12963_valid endpointPass12962_10
theorem atomReplay12962 : Numerics.SpanFeatureBounds (atomOwner ⟨12962,by decide⟩) (atomSpan ⟨12962,by decide⟩) (atomLeft ⟨12962,by decide⟩) (atomRight ⟨12962,by decide⟩) := by
  have hs : atomSpan ⟨12962,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12962,by decide⟩ = (⟨1014643,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12962,by decide⟩ = (⟨4699,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12962_0_0j0
  · exact n12962_0_0j1
  · exact n12962_0_0j2
  · exact n12962_0_0j3
  · exact n12962_0_0j4
  · exact n12962_0_0j5
  · exact n12962_0_0j6
  · exact n12962_0_0j7
  · exact n12962_0_0j8
  · exact n12962_0_0j9
  · exact n12962_0_0j10
private theorem n12963_0_0j0 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t0
private theorem n12963_0_0j1 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t1
private theorem n12963_0_0j2 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t2
private theorem n12963_0_0j3 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t3
private theorem n12963_0_0j5 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t5
private theorem n12963_0_0j6 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12963_0_0v (fun _ => activeSpan146) n12963_0_0t6
private theorem n12963_0_0j7 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t7
private theorem n12963_0_0j8 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t8
private theorem n12963_0_0j9 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12963_0_0v (by simp) n12963_0_0t9
private theorem n12963_0_0j4 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12963_valid endpointValue12964_valid endpointPass12963_4
private theorem n12963_0_0j10 : SpanFeatureComponent (atomOwner ⟨12963,by decide⟩) 146 (⟨4699,6400,by decide,by decide⟩ : ℚ) (⟨3967,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12963_valid endpointValue12964_valid endpointPass12963_10
theorem atomReplay12963 : Numerics.SpanFeatureBounds (atomOwner ⟨12963,by decide⟩) (atomSpan ⟨12963,by decide⟩) (atomLeft ⟨12963,by decide⟩) (atomRight ⟨12963,by decide⟩) := by
  have hs : atomSpan ⟨12963,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12963,by decide⟩ = (⟨4699,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12963,by decide⟩ = (⟨3967,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12963_0_0j0
  · exact n12963_0_0j1
  · exact n12963_0_0j2
  · exact n12963_0_0j3
  · exact n12963_0_0j4
  · exact n12963_0_0j5
  · exact n12963_0_0j6
  · exact n12963_0_0j7
  · exact n12963_0_0j8
  · exact n12963_0_0j9
  · exact n12963_0_0j10
private theorem n12964_0_0j0 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t0
private theorem n12964_0_0j1 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t1
private theorem n12964_0_0j2 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t2
private theorem n12964_0_0j3 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t3
private theorem n12964_0_0j5 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t5
private theorem n12964_0_0j6 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12964_0_0v (fun _ => activeSpan146) n12964_0_0t6
private theorem n12964_0_0j7 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t7
private theorem n12964_0_0j8 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t8
private theorem n12964_0_0j9 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12964_0_0v (by simp) n12964_0_0t9
private theorem n12964_0_0j4 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12964_valid endpointValue12965_valid endpointPass12964_4
private theorem n12964_0_0j10 : SpanFeatureComponent (atomOwner ⟨12964,by decide⟩) 146 (⟨3967,5400,by decide,by decide⟩ : ℚ) (⟨147,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12964_valid endpointValue12965_valid endpointPass12964_10
theorem atomReplay12964 : Numerics.SpanFeatureBounds (atomOwner ⟨12964,by decide⟩) (atomSpan ⟨12964,by decide⟩) (atomLeft ⟨12964,by decide⟩) (atomRight ⟨12964,by decide⟩) := by
  have hs : atomSpan ⟨12964,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12964,by decide⟩ = (⟨3967,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12964,by decide⟩ = (⟨147,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12964_0_0j0
  · exact n12964_0_0j1
  · exact n12964_0_0j2
  · exact n12964_0_0j3
  · exact n12964_0_0j4
  · exact n12964_0_0j5
  · exact n12964_0_0j6
  · exact n12964_0_0j7
  · exact n12964_0_0j8
  · exact n12964_0_0j9
  · exact n12964_0_0j10
private theorem n12965_0_0j0 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t0
private theorem n12965_0_0j1 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t1
private theorem n12965_0_0j2 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t2
private theorem n12965_0_0j3 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t3
private theorem n12965_0_0j5 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t5
private theorem n12965_0_0j6 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12965_0_0v (fun _ => activeSpan147) n12965_0_0t6
private theorem n12965_0_0j7 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t7
private theorem n12965_0_0j8 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t8
private theorem n12965_0_0j9 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12965_0_0v (by simp) n12965_0_0t9
private theorem n12965_0_0j4 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12965_valid endpointValue12966_valid endpointPass12965_4
private theorem n12965_0_0j10 : SpanFeatureComponent (atomOwner ⟨12965,by decide⟩) 147 (⟨147,200,by decide,by decide⟩ : ℚ) (⟨3971,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12965_valid endpointValue12966_valid endpointPass12965_10
theorem atomReplay12965 : Numerics.SpanFeatureBounds (atomOwner ⟨12965,by decide⟩) (atomSpan ⟨12965,by decide⟩) (atomLeft ⟨12965,by decide⟩) (atomRight ⟨12965,by decide⟩) := by
  have hs : atomSpan ⟨12965,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12965,by decide⟩ = (⟨147,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12965,by decide⟩ = (⟨3971,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12965_0_0j0
  · exact n12965_0_0j1
  · exact n12965_0_0j2
  · exact n12965_0_0j3
  · exact n12965_0_0j4
  · exact n12965_0_0j5
  · exact n12965_0_0j6
  · exact n12965_0_0j7
  · exact n12965_0_0j8
  · exact n12965_0_0j9
  · exact n12965_0_0j10
private theorem n12966_0_0j0 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t0
private theorem n12966_0_0j1 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t1
private theorem n12966_0_0j2 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t2
private theorem n12966_0_0j3 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t3
private theorem n12966_0_0j5 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t5
private theorem n12966_0_0j6 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12966_0_0v (fun _ => activeSpan147) n12966_0_0t6
private theorem n12966_0_0j7 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t7
private theorem n12966_0_0j8 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t8
private theorem n12966_0_0j9 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12966_0_0v (by simp) n12966_0_0t9
private theorem n12966_0_0j4 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12966_valid endpointValue12967_valid endpointPass12966_4
private theorem n12966_0_0j10 : SpanFeatureComponent (atomOwner ⟨12966,by decide⟩) 147 (⟨3971,5400,by decide,by decide⟩ : ℚ) (⟨4709,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12966_valid endpointValue12967_valid endpointPass12966_10
theorem atomReplay12966 : Numerics.SpanFeatureBounds (atomOwner ⟨12966,by decide⟩) (atomSpan ⟨12966,by decide⟩) (atomLeft ⟨12966,by decide⟩) (atomRight ⟨12966,by decide⟩) := by
  have hs : atomSpan ⟨12966,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12966,by decide⟩ = (⟨3971,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12966,by decide⟩ = (⟨4709,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12966_0_0j0
  · exact n12966_0_0j1
  · exact n12966_0_0j2
  · exact n12966_0_0j3
  · exact n12966_0_0j4
  · exact n12966_0_0j5
  · exact n12966_0_0j6
  · exact n12966_0_0j7
  · exact n12966_0_0j8
  · exact n12966_0_0j9
  · exact n12966_0_0j10
private theorem n12967_0_0j0 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t0
private theorem n12967_0_0j1 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t1
private theorem n12967_0_0j2 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t2
private theorem n12967_0_0j3 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t3
private theorem n12967_0_0j5 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t5
private theorem n12967_0_0j6 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12967_0_0v (fun _ => activeSpan147) n12967_0_0t6
private theorem n12967_0_0j7 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t7
private theorem n12967_0_0j8 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t8
private theorem n12967_0_0j9 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12967_0_0v (by simp) n12967_0_0t9
private theorem n12967_0_0j4 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12967_valid endpointValue12968_valid endpointPass12967_4
private theorem n12967_0_0j10 : SpanFeatureComponent (atomOwner ⟨12967,by decide⟩) 147 (⟨4709,6400,by decide,by decide⟩ : ℚ) (⟨497,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12967_valid endpointValue12968_valid endpointPass12967_10
theorem atomReplay12967 : Numerics.SpanFeatureBounds (atomOwner ⟨12967,by decide⟩) (atomSpan ⟨12967,by decide⟩) (atomLeft ⟨12967,by decide⟩) (atomRight ⟨12967,by decide⟩) := by
  have hs : atomSpan ⟨12967,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12967,by decide⟩ = (⟨4709,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12967,by decide⟩ = (⟨497,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12967_0_0j0
  · exact n12967_0_0j1
  · exact n12967_0_0j2
  · exact n12967_0_0j3
  · exact n12967_0_0j4
  · exact n12967_0_0j5
  · exact n12967_0_0j6
  · exact n12967_0_0j7
  · exact n12967_0_0j8
  · exact n12967_0_0j9
  · exact n12967_0_0j10
private theorem n12968_0_0j0 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t0
private theorem n12968_0_0j1 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t1
private theorem n12968_0_0j2 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t2
private theorem n12968_0_0j3 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t3
private theorem n12968_0_0j5 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t5
private theorem n12968_0_0j6 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12968_0_0v (fun _ => activeSpan147) n12968_0_0t6
private theorem n12968_0_0j7 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t7
private theorem n12968_0_0j8 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t8
private theorem n12968_0_0j9 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12968_0_0v (by simp) n12968_0_0t9
private theorem n12968_0_0j4 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12968_valid endpointValue12969_valid endpointPass12968_4
private theorem n12968_0_0j10 : SpanFeatureComponent (atomOwner ⟨12968,by decide⟩) 147 (⟨497,675,by decide,by decide⟩ : ℚ) (⟨127333,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12968_valid endpointValue12969_valid endpointPass12968_10
theorem atomReplay12968 : Numerics.SpanFeatureBounds (atomOwner ⟨12968,by decide⟩) (atomSpan ⟨12968,by decide⟩) (atomLeft ⟨12968,by decide⟩) (atomRight ⟨12968,by decide⟩) := by
  have hs : atomSpan ⟨12968,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12968,by decide⟩ = (⟨497,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12968,by decide⟩ = (⟨127333,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12968_0_0j0
  · exact n12968_0_0j1
  · exact n12968_0_0j2
  · exact n12968_0_0j3
  · exact n12968_0_0j4
  · exact n12968_0_0j5
  · exact n12968_0_0j6
  · exact n12968_0_0j7
  · exact n12968_0_0j8
  · exact n12968_0_0j9
  · exact n12968_0_0j10
private theorem n12969_0_0j0 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t0
private theorem n12969_0_0j1 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t1
private theorem n12969_0_0j2 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t2
private theorem n12969_0_0j3 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t3
private theorem n12969_0_0j5 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t5
private theorem n12969_0_0j6 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12969_0_0v (fun _ => activeSpan147) n12969_0_0t6
private theorem n12969_0_0j7 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t7
private theorem n12969_0_0j8 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t8
private theorem n12969_0_0j9 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12969_0_0v (by simp) n12969_0_0t9
private theorem n12969_0_0j4 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12969_valid endpointValue12970_valid endpointPass12969_4
private theorem n12969_0_0j10 : SpanFeatureComponent (atomOwner ⟨12969,by decide⟩) 147 (⟨127333,172800,by decide,by decide⟩ : ℚ) (⟨59,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12969_valid endpointValue12970_valid endpointPass12969_10
theorem atomReplay12969 : Numerics.SpanFeatureBounds (atomOwner ⟨12969,by decide⟩) (atomSpan ⟨12969,by decide⟩) (atomLeft ⟨12969,by decide⟩) (atomRight ⟨12969,by decide⟩) := by
  have hs : atomSpan ⟨12969,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12969,by decide⟩ = (⟨127333,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12969,by decide⟩ = (⟨59,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12969_0_0j0
  · exact n12969_0_0j1
  · exact n12969_0_0j2
  · exact n12969_0_0j3
  · exact n12969_0_0j4
  · exact n12969_0_0j5
  · exact n12969_0_0j6
  · exact n12969_0_0j7
  · exact n12969_0_0j8
  · exact n12969_0_0j9
  · exact n12969_0_0j10
private theorem n12970_0_0j0 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t0
private theorem n12970_0_0j1 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t1
private theorem n12970_0_0j2 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t2
private theorem n12970_0_0j3 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t3
private theorem n12970_0_0j5 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t5
private theorem n12970_0_0j6 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12970_0_0v (fun _ => activeSpan147) n12970_0_0t6
private theorem n12970_0_0j7 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t7
private theorem n12970_0_0j8 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t8
private theorem n12970_0_0j9 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12970_0_0v (by simp) n12970_0_0t9
private theorem n12970_0_0j4 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12970_valid endpointValue12971_valid endpointPass12970_4
private theorem n12970_0_0j10 : SpanFeatureComponent (atomOwner ⟨12970,by decide⟩) 147 (⟨59,80,by decide,by decide⟩ : ℚ) (⟨127547,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12970_valid endpointValue12971_valid endpointPass12970_10
theorem atomReplay12970 : Numerics.SpanFeatureBounds (atomOwner ⟨12970,by decide⟩) (atomSpan ⟨12970,by decide⟩) (atomLeft ⟨12970,by decide⟩) (atomRight ⟨12970,by decide⟩) := by
  have hs : atomSpan ⟨12970,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12970,by decide⟩ = (⟨59,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12970,by decide⟩ = (⟨127547,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12970_0_0j0
  · exact n12970_0_0j1
  · exact n12970_0_0j2
  · exact n12970_0_0j3
  · exact n12970_0_0j4
  · exact n12970_0_0j5
  · exact n12970_0_0j6
  · exact n12970_0_0j7
  · exact n12970_0_0j8
  · exact n12970_0_0j9
  · exact n12970_0_0j10
private theorem n12971_0_0j0 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t0
private theorem n12971_0_0j1 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t1
private theorem n12971_0_0j2 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t2
private theorem n12971_0_0j3 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t3
private theorem n12971_0_0j5 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t5
private theorem n12971_0_0j6 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12971_0_0v (fun _ => activeSpan147) n12971_0_0t6
private theorem n12971_0_0j7 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t7
private theorem n12971_0_0j8 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t8
private theorem n12971_0_0j9 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12971_0_0v (by simp) n12971_0_0t9
private theorem n12971_0_0j4 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12971_valid endpointValue12972_valid endpointPass12971_4
private theorem n12971_0_0j10 : SpanFeatureComponent (atomOwner ⟨12971,by decide⟩) 147 (⟨127547,172800,by decide,by decide⟩ : ℚ) (⟨3989,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12971_valid endpointValue12972_valid endpointPass12971_10
theorem atomReplay12971 : Numerics.SpanFeatureBounds (atomOwner ⟨12971,by decide⟩) (atomSpan ⟨12971,by decide⟩) (atomLeft ⟨12971,by decide⟩) (atomRight ⟨12971,by decide⟩) := by
  have hs : atomSpan ⟨12971,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12971,by decide⟩ = (⟨127547,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12971,by decide⟩ = (⟨3989,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12971_0_0j0
  · exact n12971_0_0j1
  · exact n12971_0_0j2
  · exact n12971_0_0j3
  · exact n12971_0_0j4
  · exact n12971_0_0j5
  · exact n12971_0_0j6
  · exact n12971_0_0j7
  · exact n12971_0_0j8
  · exact n12971_0_0j9
  · exact n12971_0_0j10
private theorem n12972_0_0j0 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t0
private theorem n12972_0_0j1 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t1
private theorem n12972_0_0j2 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t2
private theorem n12972_0_0j3 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t3
private theorem n12972_0_0j5 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t5
private theorem n12972_0_0j6 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12972_0_0v (fun _ => activeSpan147) n12972_0_0t6
private theorem n12972_0_0j7 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t7
private theorem n12972_0_0j8 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t8
private theorem n12972_0_0j9 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12972_0_0v (by simp) n12972_0_0t9
private theorem n12972_0_0j4 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12972_valid endpointValue12973_valid endpointPass12972_4
private theorem n12972_0_0j10 : SpanFeatureComponent (atomOwner ⟨12972,by decide⟩) 147 (⟨3989,5400,by decide,by decide⟩ : ℚ) (⟨4731,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12972_valid endpointValue12973_valid endpointPass12972_10
theorem atomReplay12972 : Numerics.SpanFeatureBounds (atomOwner ⟨12972,by decide⟩) (atomSpan ⟨12972,by decide⟩) (atomLeft ⟨12972,by decide⟩) (atomRight ⟨12972,by decide⟩) := by
  have hs : atomSpan ⟨12972,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12972,by decide⟩ = (⟨3989,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12972,by decide⟩ = (⟨4731,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12972_0_0j0
  · exact n12972_0_0j1
  · exact n12972_0_0j2
  · exact n12972_0_0j3
  · exact n12972_0_0j4
  · exact n12972_0_0j5
  · exact n12972_0_0j6
  · exact n12972_0_0j7
  · exact n12972_0_0j8
  · exact n12972_0_0j9
  · exact n12972_0_0j10
private theorem n12973_0_0j0 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t0
private theorem n12973_0_0j1 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t1
private theorem n12973_0_0j2 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t2
private theorem n12973_0_0j3 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t3
private theorem n12973_0_0j5 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t5
private theorem n12973_0_0j6 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12973_0_0v (fun _ => activeSpan147) n12973_0_0t6
private theorem n12973_0_0j7 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t7
private theorem n12973_0_0j8 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t8
private theorem n12973_0_0j9 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12973_0_0v (by simp) n12973_0_0t9
private theorem n12973_0_0j4 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12973_valid endpointValue12974_valid endpointPass12973_4
private theorem n12973_0_0j10 : SpanFeatureComponent (atomOwner ⟨12973,by decide⟩) 147 (⟨4731,6400,by decide,by decide⟩ : ℚ) (⟨1997,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12973_valid endpointValue12974_valid endpointPass12973_10
theorem atomReplay12973 : Numerics.SpanFeatureBounds (atomOwner ⟨12973,by decide⟩) (atomSpan ⟨12973,by decide⟩) (atomLeft ⟨12973,by decide⟩) (atomRight ⟨12973,by decide⟩) := by
  have hs : atomSpan ⟨12973,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12973,by decide⟩ = (⟨4731,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12973,by decide⟩ = (⟨1997,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12973_0_0j0
  · exact n12973_0_0j1
  · exact n12973_0_0j2
  · exact n12973_0_0j3
  · exact n12973_0_0j4
  · exact n12973_0_0j5
  · exact n12973_0_0j6
  · exact n12973_0_0j7
  · exact n12973_0_0j8
  · exact n12973_0_0j9
  · exact n12973_0_0j10
private theorem n12974_0_0j0 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t0
private theorem n12974_0_0j1 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t1
private theorem n12974_0_0j2 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t2
private theorem n12974_0_0j3 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t3
private theorem n12974_0_0j5 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t5
private theorem n12974_0_0j6 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes147) n12974_0_0v (fun _ => activeSpan147) n12974_0_0t6
private theorem n12974_0_0j7 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t7
private theorem n12974_0_0j8 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t8
private theorem n12974_0_0j9 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12974_0_0v (by simp) n12974_0_0t9
private theorem n12974_0_0j4 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion162.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12974_valid endpointValue12975_valid endpointPass12974_4
private theorem n12974_0_0j10 : SpanFeatureComponent (atomOwner ⟨12974,by decide⟩) 147 (⟨1997,2700,by decide,by decide⟩ : ℚ) (⟨37,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion315.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12974_valid endpointValue12975_valid endpointPass12974_10
theorem atomReplay12974 : Numerics.SpanFeatureBounds (atomOwner ⟨12974,by decide⟩) (atomSpan ⟨12974,by decide⟩) (atomLeft ⟨12974,by decide⟩) (atomRight ⟨12974,by decide⟩) := by
  have hs : atomSpan ⟨12974,by decide⟩ = 147 := by decide +kernel
  have hl : atomLeft ⟨12974,by decide⟩ = (⟨1997,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12974,by decide⟩ = (⟨37,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12974_0_0j0
  · exact n12974_0_0j1
  · exact n12974_0_0j2
  · exact n12974_0_0j3
  · exact n12974_0_0j4
  · exact n12974_0_0j5
  · exact n12974_0_0j6
  · exact n12974_0_0j7
  · exact n12974_0_0j8
  · exact n12974_0_0j9
  · exact n12974_0_0j10
private theorem n12975_0_0j0 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t0
private theorem n12975_0_0j1 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t1
private theorem n12975_0_0j2 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t2
private theorem n12975_0_0j3 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t3
private theorem n12975_0_0j5 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t5
private theorem n12975_0_0j6 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12975_0_0v (fun _ => activeSpan148) n12975_0_0t6
private theorem n12975_0_0j7 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t7
private theorem n12975_0_0j8 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t8
private theorem n12975_0_0j9 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12975_0_0v (by simp) n12975_0_0t9
private theorem n12975_0_0j4 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12975_valid endpointValue12976_valid endpointPass12975_4
private theorem n12975_0_0j10 : SpanFeatureComponent (atomOwner ⟨12975,by decide⟩) 148 (⟨37,50,by decide,by decide⟩ : ℚ) (⟨1999,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12975_valid endpointValue12976_valid endpointPass12975_10
theorem atomReplay12975 : Numerics.SpanFeatureBounds (atomOwner ⟨12975,by decide⟩) (atomSpan ⟨12975,by decide⟩) (atomLeft ⟨12975,by decide⟩) (atomRight ⟨12975,by decide⟩) := by
  have hs : atomSpan ⟨12975,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12975,by decide⟩ = (⟨37,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12975,by decide⟩ = (⟨1999,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12975_0_0j0
  · exact n12975_0_0j1
  · exact n12975_0_0j2
  · exact n12975_0_0j3
  · exact n12975_0_0j4
  · exact n12975_0_0j5
  · exact n12975_0_0j6
  · exact n12975_0_0j7
  · exact n12975_0_0j8
  · exact n12975_0_0j9
  · exact n12975_0_0j10
private theorem n12976_0_0j0 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t0
private theorem n12976_0_0j1 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t1
private theorem n12976_0_0j2 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t2
private theorem n12976_0_0j3 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t3
private theorem n12976_0_0j5 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t5
private theorem n12976_0_0j6 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12976_0_0v (fun _ => activeSpan148) n12976_0_0t6
private theorem n12976_0_0j7 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t7
private theorem n12976_0_0j8 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t8
private theorem n12976_0_0j9 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12976_0_0v (by simp) n12976_0_0t9
private theorem n12976_0_0j4 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12976_valid endpointValue12977_valid endpointPass12976_4
private theorem n12976_0_0j10 : SpanFeatureComponent (atomOwner ⟨12976,by decide⟩) 148 (⟨1999,2700,by decide,by decide⟩ : ℚ) (⟨4003,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12976_valid endpointValue12977_valid endpointPass12976_10
theorem atomReplay12976 : Numerics.SpanFeatureBounds (atomOwner ⟨12976,by decide⟩) (atomSpan ⟨12976,by decide⟩) (atomLeft ⟨12976,by decide⟩) (atomRight ⟨12976,by decide⟩) := by
  have hs : atomSpan ⟨12976,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12976,by decide⟩ = (⟨1999,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12976,by decide⟩ = (⟨4003,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12976_0_0j0
  · exact n12976_0_0j1
  · exact n12976_0_0j2
  · exact n12976_0_0j3
  · exact n12976_0_0j4
  · exact n12976_0_0j5
  · exact n12976_0_0j6
  · exact n12976_0_0j7
  · exact n12976_0_0j8
  · exact n12976_0_0j9
  · exact n12976_0_0j10
private theorem n12977_0_0j0 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t0
private theorem n12977_0_0j1 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t1
private theorem n12977_0_0j2 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t2
private theorem n12977_0_0j3 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t3
private theorem n12977_0_0j5 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t5
private theorem n12977_0_0j6 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12977_0_0v (fun _ => activeSpan148) n12977_0_0t6
private theorem n12977_0_0j7 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t7
private theorem n12977_0_0j8 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t8
private theorem n12977_0_0j9 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12977_0_0v (by simp) n12977_0_0t9
private theorem n12977_0_0j4 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12977_valid endpointValue12978_valid endpointPass12977_4
private theorem n12977_0_0j10 : SpanFeatureComponent (atomOwner ⟨12977,by decide⟩) 148 (⟨4003,5400,by decide,by decide⟩ : ℚ) (⟨128197,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12977_valid endpointValue12978_valid endpointPass12977_10
theorem atomReplay12977 : Numerics.SpanFeatureBounds (atomOwner ⟨12977,by decide⟩) (atomSpan ⟨12977,by decide⟩) (atomLeft ⟨12977,by decide⟩) (atomRight ⟨12977,by decide⟩) := by
  have hs : atomSpan ⟨12977,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12977,by decide⟩ = (⟨4003,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12977,by decide⟩ = (⟨128197,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12977_0_0j0
  · exact n12977_0_0j1
  · exact n12977_0_0j2
  · exact n12977_0_0j3
  · exact n12977_0_0j4
  · exact n12977_0_0j5
  · exact n12977_0_0j6
  · exact n12977_0_0j7
  · exact n12977_0_0j8
  · exact n12977_0_0j9
  · exact n12977_0_0j10
private theorem n12978_0_0j0 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t0
private theorem n12978_0_0j1 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t1
private theorem n12978_0_0j2 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t2
private theorem n12978_0_0j3 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t3
private theorem n12978_0_0j5 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t5
private theorem n12978_0_0j6 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12978_0_0v (fun _ => activeSpan148) n12978_0_0t6
private theorem n12978_0_0j7 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t7
private theorem n12978_0_0j8 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t8
private theorem n12978_0_0j9 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12978_0_0v (by simp) n12978_0_0t9
private theorem n12978_0_0j4 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12978_valid endpointValue12979_valid endpointPass12978_4
private theorem n12978_0_0j10 : SpanFeatureComponent (atomOwner ⟨12978,by decide⟩) 148 (⟨128197,172800,by decide,by decide⟩ : ℚ) (⟨297,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12978_valid endpointValue12979_valid endpointPass12978_10
theorem atomReplay12978 : Numerics.SpanFeatureBounds (atomOwner ⟨12978,by decide⟩) (atomSpan ⟨12978,by decide⟩) (atomLeft ⟨12978,by decide⟩) (atomRight ⟨12978,by decide⟩) := by
  have hs : atomSpan ⟨12978,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12978,by decide⟩ = (⟨128197,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12978,by decide⟩ = (⟨297,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12978_0_0j0
  · exact n12978_0_0j1
  · exact n12978_0_0j2
  · exact n12978_0_0j3
  · exact n12978_0_0j4
  · exact n12978_0_0j5
  · exact n12978_0_0j6
  · exact n12978_0_0j7
  · exact n12978_0_0j8
  · exact n12978_0_0j9
  · exact n12978_0_0j10
private theorem n12979_0_0j0 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t0
private theorem n12979_0_0j1 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t1
private theorem n12979_0_0j2 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t2
private theorem n12979_0_0j3 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t3
private theorem n12979_0_0j5 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t5
private theorem n12979_0_0j6 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12979_0_0v (fun _ => activeSpan148) n12979_0_0t6
private theorem n12979_0_0j7 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t7
private theorem n12979_0_0j8 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t8
private theorem n12979_0_0j9 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12979_0_0v (by simp) n12979_0_0t9
private theorem n12979_0_0j4 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12979_valid endpointValue12980_valid endpointPass12979_4
private theorem n12979_0_0j10 : SpanFeatureComponent (atomOwner ⟨12979,by decide⟩) 148 (⟨297,400,by decide,by decide⟩ : ℚ) (⟨128411,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12979_valid endpointValue12980_valid endpointPass12979_10
theorem atomReplay12979 : Numerics.SpanFeatureBounds (atomOwner ⟨12979,by decide⟩) (atomSpan ⟨12979,by decide⟩) (atomLeft ⟨12979,by decide⟩) (atomRight ⟨12979,by decide⟩) := by
  have hs : atomSpan ⟨12979,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12979,by decide⟩ = (⟨297,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12979,by decide⟩ = (⟨128411,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12979_0_0j0
  · exact n12979_0_0j1
  · exact n12979_0_0j2
  · exact n12979_0_0j3
  · exact n12979_0_0j4
  · exact n12979_0_0j5
  · exact n12979_0_0j6
  · exact n12979_0_0j7
  · exact n12979_0_0j8
  · exact n12979_0_0j9
  · exact n12979_0_0j10
private theorem n12980_0_0j0 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t0
private theorem n12980_0_0j1 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t1
private theorem n12980_0_0j2 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t2
private theorem n12980_0_0j3 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t3
private theorem n12980_0_0j5 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t5
private theorem n12980_0_0j6 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12980_0_0v (fun _ => activeSpan148) n12980_0_0t6
private theorem n12980_0_0j7 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t7
private theorem n12980_0_0j8 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t8
private theorem n12980_0_0j9 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12980_0_0v (by simp) n12980_0_0t9
private theorem n12980_0_0j4 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12980_valid endpointValue12981_valid endpointPass12980_4
private theorem n12980_0_0j10 : SpanFeatureComponent (atomOwner ⟨12980,by decide⟩) 148 (⟨128411,172800,by decide,by decide⟩ : ℚ) (⟨502,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12980_valid endpointValue12981_valid endpointPass12980_10
theorem atomReplay12980 : Numerics.SpanFeatureBounds (atomOwner ⟨12980,by decide⟩) (atomSpan ⟨12980,by decide⟩) (atomLeft ⟨12980,by decide⟩) (atomRight ⟨12980,by decide⟩) := by
  have hs : atomSpan ⟨12980,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12980,by decide⟩ = (⟨128411,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12980,by decide⟩ = (⟨502,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12980_0_0j0
  · exact n12980_0_0j1
  · exact n12980_0_0j2
  · exact n12980_0_0j3
  · exact n12980_0_0j4
  · exact n12980_0_0j5
  · exact n12980_0_0j6
  · exact n12980_0_0j7
  · exact n12980_0_0j8
  · exact n12980_0_0j9
  · exact n12980_0_0j10
private theorem n12981_0_0j0 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t0
private theorem n12981_0_0j1 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t1
private theorem n12981_0_0j2 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t2
private theorem n12981_0_0j3 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t3
private theorem n12981_0_0j5 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t5
private theorem n12981_0_0j6 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12981_0_0v (fun _ => activeSpan148) n12981_0_0t6
private theorem n12981_0_0j7 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t7
private theorem n12981_0_0j8 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t8
private theorem n12981_0_0j9 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12981_0_0v (by simp) n12981_0_0t9
private theorem n12981_0_0j4 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12981_valid endpointValue12982_valid endpointPass12981_4
private theorem n12981_0_0j10 : SpanFeatureComponent (atomOwner ⟨12981,by decide⟩) 148 (⟨502,675,by decide,by decide⟩ : ℚ) (⟨4021,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12981_valid endpointValue12982_valid endpointPass12981_10
theorem atomReplay12981 : Numerics.SpanFeatureBounds (atomOwner ⟨12981,by decide⟩) (atomSpan ⟨12981,by decide⟩) (atomLeft ⟨12981,by decide⟩) (atomRight ⟨12981,by decide⟩) := by
  have hs : atomSpan ⟨12981,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12981,by decide⟩ = (⟨502,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12981,by decide⟩ = (⟨4021,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12981_0_0j0
  · exact n12981_0_0j1
  · exact n12981_0_0j2
  · exact n12981_0_0j3
  · exact n12981_0_0j4
  · exact n12981_0_0j5
  · exact n12981_0_0j6
  · exact n12981_0_0j7
  · exact n12981_0_0j8
  · exact n12981_0_0j9
  · exact n12981_0_0j10
private theorem n12982_0_0j0 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t0
private theorem n12982_0_0j1 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t1
private theorem n12982_0_0j2 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t2
private theorem n12982_0_0j3 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t3
private theorem n12982_0_0j5 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t5
private theorem n12982_0_0j6 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes148) n12982_0_0v (fun _ => activeSpan148) n12982_0_0t6
private theorem n12982_0_0j7 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t7
private theorem n12982_0_0j8 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t8
private theorem n12982_0_0j9 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12982_0_0v (by simp) n12982_0_0t9
private theorem n12982_0_0j4 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion163.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12982_valid endpointValue12983_valid endpointPass12982_4
private theorem n12982_0_0j10 : SpanFeatureComponent (atomOwner ⟨12982,by decide⟩) 148 (⟨4021,5400,by decide,by decide⟩ : ℚ) (⟨149,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion316.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12982_valid endpointValue12983_valid endpointPass12982_10
theorem atomReplay12982 : Numerics.SpanFeatureBounds (atomOwner ⟨12982,by decide⟩) (atomSpan ⟨12982,by decide⟩) (atomLeft ⟨12982,by decide⟩) (atomRight ⟨12982,by decide⟩) := by
  have hs : atomSpan ⟨12982,by decide⟩ = 148 := by decide +kernel
  have hl : atomLeft ⟨12982,by decide⟩ = (⟨4021,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12982,by decide⟩ = (⟨149,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12982_0_0j0
  · exact n12982_0_0j1
  · exact n12982_0_0j2
  · exact n12982_0_0j3
  · exact n12982_0_0j4
  · exact n12982_0_0j5
  · exact n12982_0_0j6
  · exact n12982_0_0j7
  · exact n12982_0_0j8
  · exact n12982_0_0j9
  · exact n12982_0_0j10
private theorem n12983_0_0j0 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t0
private theorem n12983_0_0j1 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t1
private theorem n12983_0_0j2 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t2
private theorem n12983_0_0j3 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t3
private theorem n12983_0_0j5 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t5
private theorem n12983_0_0j6 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes149) n12983_0_0v (fun _ => activeSpan149) n12983_0_0t6
private theorem n12983_0_0j7 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t7
private theorem n12983_0_0j8 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t8
private theorem n12983_0_0j9 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12983_0_0v (by simp) n12983_0_0t9
private theorem n12983_0_0j4 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion164.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12983_valid endpointValue12984_valid endpointPass12983_4
private theorem n12983_0_0j10 : SpanFeatureComponent (atomOwner ⟨12983,by decide⟩) 149 (⟨149,200,by decide,by decide⟩ : ℚ) (⟨403,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion317.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12983_valid endpointValue12984_valid endpointPass12983_10
theorem atomReplay12983 : Numerics.SpanFeatureBounds (atomOwner ⟨12983,by decide⟩) (atomSpan ⟨12983,by decide⟩) (atomLeft ⟨12983,by decide⟩) (atomRight ⟨12983,by decide⟩) := by
  have hs : atomSpan ⟨12983,by decide⟩ = 149 := by decide +kernel
  have hl : atomLeft ⟨12983,by decide⟩ = (⟨149,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12983,by decide⟩ = (⟨403,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12983_0_0j0
  · exact n12983_0_0j1
  · exact n12983_0_0j2
  · exact n12983_0_0j3
  · exact n12983_0_0j4
  · exact n12983_0_0j5
  · exact n12983_0_0j6
  · exact n12983_0_0j7
  · exact n12983_0_0j8
  · exact n12983_0_0j9
  · exact n12983_0_0j10
private theorem n12984_0_0j0 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t0
private theorem n12984_0_0j1 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t1
private theorem n12984_0_0j2 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t2
private theorem n12984_0_0j3 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t3
private theorem n12984_0_0j5 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t5
private theorem n12984_0_0j6 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes149) n12984_0_0v (fun _ => activeSpan149) n12984_0_0t6
private theorem n12984_0_0j7 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t7
private theorem n12984_0_0j8 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t8
private theorem n12984_0_0j9 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12984_0_0v (by simp) n12984_0_0t9
private theorem n12984_0_0j4 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion164.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12984_valid endpointValue12985_valid endpointPass12984_4
private theorem n12984_0_0j10 : SpanFeatureComponent (atomOwner ⟨12984,by decide⟩) 149 (⟨403,540,by decide,by decide⟩ : ℚ) (⟨299,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion317.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12984_valid endpointValue12985_valid endpointPass12984_10
theorem atomReplay12984 : Numerics.SpanFeatureBounds (atomOwner ⟨12984,by decide⟩) (atomSpan ⟨12984,by decide⟩) (atomLeft ⟨12984,by decide⟩) (atomRight ⟨12984,by decide⟩) := by
  have hs : atomSpan ⟨12984,by decide⟩ = 149 := by decide +kernel
  have hl : atomLeft ⟨12984,by decide⟩ = (⟨403,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12984,by decide⟩ = (⟨299,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12984_0_0j0
  · exact n12984_0_0j1
  · exact n12984_0_0j2
  · exact n12984_0_0j3
  · exact n12984_0_0j4
  · exact n12984_0_0j5
  · exact n12984_0_0j6
  · exact n12984_0_0j7
  · exact n12984_0_0j8
  · exact n12984_0_0j9
  · exact n12984_0_0j10
private theorem n12985_0_0j0 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t0
private theorem n12985_0_0j1 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t1
private theorem n12985_0_0j2 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t2
private theorem n12985_0_0j3 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t3
private theorem n12985_0_0j5 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t5
private theorem n12985_0_0j6 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes149) n12985_0_0v (fun _ => activeSpan149) n12985_0_0t6
private theorem n12985_0_0j7 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t7
private theorem n12985_0_0j8 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t8
private theorem n12985_0_0j9 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12985_0_0v (by simp) n12985_0_0t9
private theorem n12985_0_0j4 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion164.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12985_valid endpointValue12986_valid endpointPass12985_4
private theorem n12985_0_0j10 : SpanFeatureComponent (atomOwner ⟨12985,by decide⟩) 149 (⟨299,400,by decide,by decide⟩ : ℚ) (⟨4043,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion317.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12985_valid endpointValue12986_valid endpointPass12985_10
theorem atomReplay12985 : Numerics.SpanFeatureBounds (atomOwner ⟨12985,by decide⟩) (atomSpan ⟨12985,by decide⟩) (atomLeft ⟨12985,by decide⟩) (atomRight ⟨12985,by decide⟩) := by
  have hs : atomSpan ⟨12985,by decide⟩ = 149 := by decide +kernel
  have hl : atomLeft ⟨12985,by decide⟩ = (⟨299,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12985,by decide⟩ = (⟨4043,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12985_0_0j0
  · exact n12985_0_0j1
  · exact n12985_0_0j2
  · exact n12985_0_0j3
  · exact n12985_0_0j4
  · exact n12985_0_0j5
  · exact n12985_0_0j6
  · exact n12985_0_0j7
  · exact n12985_0_0j8
  · exact n12985_0_0j9
  · exact n12985_0_0j10
private theorem n12986_0_0j0 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_0_0v (by simp) n12986_0_0t0
private theorem n12986_0_0j1 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_0_0v (by simp) n12986_0_0t1
private theorem n12986_0_0j2 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_0_0v (by simp) n12986_0_0t2
private theorem n12986_0_0j3 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_0_0v (by simp) n12986_0_0t3
private theorem n12986_0_0j6 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes149) n12986_0_0v (fun _ => activeSpan149) n12986_0_0t6
private theorem n12986_0_0j7 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_0_0v (by simp) n12986_0_0t7
private theorem n12986_0_0j8 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_0_0v (by simp) n12986_0_0t8
private theorem n12986_0_0j9 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_0_0v (by simp) n12986_0_0t9
private theorem n12986_2_0j5 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨959,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_2_0v (by simp) n12986_2_0t5
private theorem n12986_2_1j5 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨959,1280,by decide,by decide⟩ : ℚ) (⟨506,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_2_1v (by simp) n12986_2_1t5
private theorem n12986_1_0j5 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨506,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12986_2_0j5 n12986_2_1j5
private theorem n12986_1_1j5 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨506,675,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12986_1_1v (by simp) n12986_1_1t5
private theorem n12986_0_0j5 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12986_1_0j5 n12986_1_1j5
private theorem n12986_0_0j4 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion164.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12986_valid endpointValue12987_valid endpointPass12986_4
private theorem n12986_0_0j10 : SpanFeatureComponent (atomOwner ⟨12986,by decide⟩) 149 (⟨4043,5400,by decide,by decide⟩ : ℚ) (⟨3,4,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion317.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12986_valid endpointValue12987_valid endpointPass12986_10
theorem atomReplay12986 : Numerics.SpanFeatureBounds (atomOwner ⟨12986,by decide⟩) (atomSpan ⟨12986,by decide⟩) (atomLeft ⟨12986,by decide⟩) (atomRight ⟨12986,by decide⟩) := by
  have hs : atomSpan ⟨12986,by decide⟩ = 149 := by decide +kernel
  have hl : atomLeft ⟨12986,by decide⟩ = (⟨4043,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12986,by decide⟩ = (⟨3,4,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12986_0_0j0
  · exact n12986_0_0j1
  · exact n12986_0_0j2
  · exact n12986_0_0j3
  · exact n12986_0_0j4
  · exact n12986_0_0j5
  · exact n12986_0_0j6
  · exact n12986_0_0j7
  · exact n12986_0_0j8
  · exact n12986_0_0j9
  · exact n12986_0_0j10
private theorem n12987_0_0j0 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_0_0v (by simp) n12987_0_0t0
private theorem n12987_0_0j1 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_0_0v (by simp) n12987_0_0t1
private theorem n12987_0_0j2 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_0_0v (by simp) n12987_0_0t2
private theorem n12987_0_0j3 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_0_0v (by simp) n12987_0_0t3
private theorem n12987_0_0j6 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes150) n12987_0_0v (fun _ => activeSpan150) n12987_0_0t6
private theorem n12987_0_0j7 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_0_0v (by simp) n12987_0_0t7
private theorem n12987_0_0j8 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_0_0v (by simp) n12987_0_0t8
private theorem n12987_0_0j9 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_0_0v (by simp) n12987_0_0t9
private theorem n12987_1_0j5 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨1013,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_1_0v (by simp) n12987_1_0t5
private theorem n12987_1_1j5 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨1013,1350,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12987_1_1v (by simp) n12987_1_1t5
private theorem n12987_0_0j5 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12987_1_0j5 n12987_1_1j5
private theorem n12987_0_0j4 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion165.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12987_valid endpointValue12988_valid endpointPass12987_4
private theorem n12987_0_0j10 : SpanFeatureComponent (atomOwner ⟨12987,by decide⟩) 150 (⟨3,4,by decide,by decide⟩ : ℚ) (⟨4057,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion318.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12987_valid endpointValue12988_valid endpointPass12987_10
theorem atomReplay12987 : Numerics.SpanFeatureBounds (atomOwner ⟨12987,by decide⟩) (atomSpan ⟨12987,by decide⟩) (atomLeft ⟨12987,by decide⟩) (atomRight ⟨12987,by decide⟩) := by
  have hs : atomSpan ⟨12987,by decide⟩ = 150 := by decide +kernel
  have hl : atomLeft ⟨12987,by decide⟩ = (⟨3,4,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12987,by decide⟩ = (⟨4057,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12987_0_0j0
  · exact n12987_0_0j1
  · exact n12987_0_0j2
  · exact n12987_0_0j3
  · exact n12987_0_0j4
  · exact n12987_0_0j5
  · exact n12987_0_0j6
  · exact n12987_0_0j7
  · exact n12987_0_0j8
  · exact n12987_0_0j9
  · exact n12987_0_0j10
private theorem n12988_0_0j0 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_0_0v (by simp) n12988_0_0t0
private theorem n12988_0_0j1 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_0_0v (by simp) n12988_0_0t1
private theorem n12988_0_0j2 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_0_0v (by simp) n12988_0_0t2
private theorem n12988_0_0j3 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_0_0v (by simp) n12988_0_0t3
private theorem n12988_0_0j6 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes150) n12988_0_0v (fun _ => activeSpan150) n12988_0_0t6
private theorem n12988_0_0j7 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_0_0v (by simp) n12988_0_0t7
private theorem n12988_0_0j8 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_0_0v (by simp) n12988_0_0t8
private theorem n12988_0_0j9 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_0_0v (by simp) n12988_0_0t9
private theorem n12988_1_0j5 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨5197,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_1_0v (by simp) n12988_1_0t5
private theorem n12988_1_1j5 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨5197,6912,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12988_1_1v (by simp) n12988_1_1t5
private theorem n12988_0_0j5 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12988_1_0j5 n12988_1_1j5
private theorem n12988_0_0j4 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion165.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12988_valid endpointValue12989_valid endpointPass12988_4
private theorem n12988_0_0j10 : SpanFeatureComponent (atomOwner ⟨12988,by decide⟩) 150 (⟨4057,5400,by decide,by decide⟩ : ℚ) (⟨301,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion318.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12988_valid endpointValue12989_valid endpointPass12988_10
theorem atomReplay12988 : Numerics.SpanFeatureBounds (atomOwner ⟨12988,by decide⟩) (atomSpan ⟨12988,by decide⟩) (atomLeft ⟨12988,by decide⟩) (atomRight ⟨12988,by decide⟩) := by
  have hs : atomSpan ⟨12988,by decide⟩ = 150 := by decide +kernel
  have hl : atomLeft ⟨12988,by decide⟩ = (⟨4057,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12988,by decide⟩ = (⟨301,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12988_0_0j0
  · exact n12988_0_0j1
  · exact n12988_0_0j2
  · exact n12988_0_0j3
  · exact n12988_0_0j4
  · exact n12988_0_0j5
  · exact n12988_0_0j6
  · exact n12988_0_0j7
  · exact n12988_0_0j8
  · exact n12988_0_0j9
  · exact n12988_0_0j10
private theorem n12989_0_0j0 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_0_0v (by simp) n12989_0_0t0
private theorem n12989_0_0j1 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_0_0v (by simp) n12989_0_0t1
private theorem n12989_0_0j2 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_0_0v (by simp) n12989_0_0t2
private theorem n12989_0_0j3 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_0_0v (by simp) n12989_0_0t3
private theorem n12989_0_0j6 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes150) n12989_0_0v (fun _ => activeSpan150) n12989_0_0t6
private theorem n12989_0_0j7 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_0_0v (by simp) n12989_0_0t7
private theorem n12989_0_0j8 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_0_0v (by simp) n12989_0_0t8
private theorem n12989_0_0j9 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_0_0v (by simp) n12989_0_0t9
private theorem n12989_1_0j5 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨130139,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_1_0v (by simp) n12989_1_0t5
private theorem n12989_1_1j5 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨130139,172800,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12989_1_1v (by simp) n12989_1_1t5
private theorem n12989_0_0j5 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12989_1_0j5 n12989_1_1j5
private theorem n12989_0_0j4 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion165.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12989_valid endpointValue12990_valid endpointPass12989_4
private theorem n12989_0_0j10 : SpanFeatureComponent (atomOwner ⟨12989,by decide⟩) 150 (⟨301,400,by decide,by decide⟩ : ℚ) (⟨407,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion318.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12989_valid endpointValue12990_valid endpointPass12989_10
theorem atomReplay12989 : Numerics.SpanFeatureBounds (atomOwner ⟨12989,by decide⟩) (atomSpan ⟨12989,by decide⟩) (atomLeft ⟨12989,by decide⟩) (atomRight ⟨12989,by decide⟩) := by
  have hs : atomSpan ⟨12989,by decide⟩ = 150 := by decide +kernel
  have hl : atomLeft ⟨12989,by decide⟩ = (⟨301,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12989,by decide⟩ = (⟨407,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12989_0_0j0
  · exact n12989_0_0j1
  · exact n12989_0_0j2
  · exact n12989_0_0j3
  · exact n12989_0_0j4
  · exact n12989_0_0j5
  · exact n12989_0_0j6
  · exact n12989_0_0j7
  · exact n12989_0_0j8
  · exact n12989_0_0j9
  · exact n12989_0_0j10
private theorem n12990_0_0j0 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_0_0v (by simp) n12990_0_0t0
private theorem n12990_0_0j1 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_0_0v (by simp) n12990_0_0t1
private theorem n12990_0_0j2 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_0_0v (by simp) n12990_0_0t2
private theorem n12990_0_0j3 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_0_0v (by simp) n12990_0_0t3
private theorem n12990_0_0j6 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes150) n12990_0_0v (fun _ => activeSpan150) n12990_0_0t6
private theorem n12990_0_0j7 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_0_0v (by simp) n12990_0_0t7
private theorem n12990_0_0j8 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_0_0v (by simp) n12990_0_0t8
private theorem n12990_0_0j9 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_0_0v (by simp) n12990_0_0t9
private theorem n12990_1_0j5 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨163,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_1_0v (by simp) n12990_1_0t5
private theorem n12990_1_1j5 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨163,216,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12990_1_1v (by simp) n12990_1_1t5
private theorem n12990_0_0j5 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12990_1_0j5 n12990_1_1j5
private theorem n12990_0_0j4 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion165.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12990_valid endpointValue12991_valid endpointPass12990_4
private theorem n12990_0_0j10 : SpanFeatureComponent (atomOwner ⟨12990,by decide⟩) 150 (⟨407,540,by decide,by decide⟩ : ℚ) (⟨151,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion318.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12990_valid endpointValue12991_valid endpointPass12990_10
theorem atomReplay12990 : Numerics.SpanFeatureBounds (atomOwner ⟨12990,by decide⟩) (atomSpan ⟨12990,by decide⟩) (atomLeft ⟨12990,by decide⟩) (atomRight ⟨12990,by decide⟩) := by
  have hs : atomSpan ⟨12990,by decide⟩ = 150 := by decide +kernel
  have hl : atomLeft ⟨12990,by decide⟩ = (⟨407,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12990,by decide⟩ = (⟨151,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12990_0_0j0
  · exact n12990_0_0j1
  · exact n12990_0_0j2
  · exact n12990_0_0j3
  · exact n12990_0_0j4
  · exact n12990_0_0j5
  · exact n12990_0_0j6
  · exact n12990_0_0j7
  · exact n12990_0_0j8
  · exact n12990_0_0j9
  · exact n12990_0_0j10
private theorem n12991_0_0j0 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_0_0v (by simp) n12991_0_0t0
private theorem n12991_0_0j1 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_0_0v (by simp) n12991_0_0t1
private theorem n12991_0_0j2 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_0_0v (by simp) n12991_0_0t2
private theorem n12991_0_0j3 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_0_0v (by simp) n12991_0_0t3
private theorem n12991_0_0j6 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes151) n12991_0_0v (fun _ => activeSpan151) n12991_0_0t6
private theorem n12991_0_0j7 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_0_0v (by simp) n12991_0_0t7
private theorem n12991_0_0j8 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_0_0v (by simp) n12991_0_0t8
private theorem n12991_0_0j9 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_0_0v (by simp) n12991_0_0t9
private theorem n12991_1_0j5 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨4079,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_1_0v (by simp) n12991_1_0t5
private theorem n12991_1_1j5 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨4079,5400,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12991_1_1v (by simp) n12991_1_1t5
private theorem n12991_0_0j5 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12991_1_0j5 n12991_1_1j5
private theorem n12991_0_0j4 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion166.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12991_valid endpointValue12992_valid endpointPass12991_4
private theorem n12991_0_0j10 : SpanFeatureComponent (atomOwner ⟨12991,by decide⟩) 151 (⟨151,200,by decide,by decide⟩ : ℚ) (⟨1021,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion319.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12991_valid endpointValue12992_valid endpointPass12991_10
theorem atomReplay12991 : Numerics.SpanFeatureBounds (atomOwner ⟨12991,by decide⟩) (atomSpan ⟨12991,by decide⟩) (atomLeft ⟨12991,by decide⟩) (atomRight ⟨12991,by decide⟩) := by
  have hs : atomSpan ⟨12991,by decide⟩ = 151 := by decide +kernel
  have hl : atomLeft ⟨12991,by decide⟩ = (⟨151,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12991,by decide⟩ = (⟨1021,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12991_0_0j0
  · exact n12991_0_0j1
  · exact n12991_0_0j2
  · exact n12991_0_0j3
  · exact n12991_0_0j4
  · exact n12991_0_0j5
  · exact n12991_0_0j6
  · exact n12991_0_0j7
  · exact n12991_0_0j8
  · exact n12991_0_0j9
  · exact n12991_0_0j10

theorem replayPart405 : CoversIndices AtomReplayed 12960 12992 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12960 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12960
  · intro h
    exact atomReplay12961
  · intro h
    exact atomReplay12962
  · intro h
    exact atomReplay12963
  · intro h
    exact atomReplay12964
  · intro h
    exact atomReplay12965
  · intro h
    exact atomReplay12966
  · intro h
    exact atomReplay12967
  · intro h
    exact atomReplay12968
  · intro h
    exact atomReplay12969
  · intro h
    exact atomReplay12970
  · intro h
    exact atomReplay12971
  · intro h
    exact atomReplay12972
  · intro h
    exact atomReplay12973
  · intro h
    exact atomReplay12974
  · intro h
    exact atomReplay12975
  · intro h
    exact atomReplay12976
  · intro h
    exact atomReplay12977
  · intro h
    exact atomReplay12978
  · intro h
    exact atomReplay12979
  · intro h
    exact atomReplay12980
  · intro h
    exact atomReplay12981
  · intro h
    exact atomReplay12982
  · intro h
    exact atomReplay12983
  · intro h
    exact atomReplay12984
  · intro h
    exact atomReplay12985
  · intro h
    exact atomReplay12986
  · intro h
    exact atomReplay12987
  · intro h
    exact atomReplay12988
  · intro h
    exact atomReplay12989
  · intro h
    exact atomReplay12990
  · intro h
    exact atomReplay12991
end Frankl.CertificateFeature
