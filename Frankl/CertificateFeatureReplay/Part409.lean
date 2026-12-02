import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part409
import Frankl.CertificateFeatureReplay.Part407
import Frankl.CertificateActiveSets.Part049
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part026
import Frankl.CertificateDerivativeRegions.Part045
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n13088_0_0j0 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t0
private theorem n13088_0_0j1 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t1
private theorem n13088_0_0j2 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t2
private theorem n13088_0_0j3 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t3
private theorem n13088_0_0j5 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t5
private theorem n13088_0_0j6 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13088_0_0v (fun _ => activeSpan198) n13088_0_0t6
private theorem n13088_0_0j7 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t7
private theorem n13088_0_0j8 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t8
private theorem n13088_0_0j9 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13088_0_0v (by simp) n13088_0_0t9
private theorem n13088_0_0j4 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13088_valid endpointValue13089_valid endpointPass13088_4
private theorem n13088_0_0j10 : SpanFeatureComponent (atomOwner ⟨13088,by decide⟩) 198 (⟨10958579,11059200,by decide,by decide⟩ : ℚ) (⟨1369997,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13088_valid endpointValue13089_valid endpointPass13088_10
theorem atomReplay13088 : Numerics.SpanFeatureBounds (atomOwner ⟨13088,by decide⟩) (atomSpan ⟨13088,by decide⟩) (atomLeft ⟨13088,by decide⟩) (atomRight ⟨13088,by decide⟩) := by
  have hs : atomSpan ⟨13088,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13088,by decide⟩ = (⟨10958579,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13088,by decide⟩ = (⟨1369997,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13088_0_0j0
  · exact n13088_0_0j1
  · exact n13088_0_0j2
  · exact n13088_0_0j3
  · exact n13088_0_0j4
  · exact n13088_0_0j5
  · exact n13088_0_0j6
  · exact n13088_0_0j7
  · exact n13088_0_0j8
  · exact n13088_0_0j9
  · exact n13088_0_0j10
private theorem n13089_0_0j0 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t0
private theorem n13089_0_0j1 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t1
private theorem n13089_0_0j2 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t2
private theorem n13089_0_0j3 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t3
private theorem n13089_0_0j5 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t5
private theorem n13089_0_0j6 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13089_0_0v (fun _ => activeSpan198) n13089_0_0t6
private theorem n13089_0_0j7 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t7
private theorem n13089_0_0j8 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t8
private theorem n13089_0_0j9 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13089_0_0v (by simp) n13089_0_0t9
private theorem n13089_0_0j4 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13089_valid endpointValue13090_valid endpointPass13089_4
private theorem n13089_0_0j10 : SpanFeatureComponent (atomOwner ⟨13089,by decide⟩) 198 (⟨1369997,1382400,by decide,by decide⟩ : ℚ) (⟨405979,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13089_valid endpointValue13090_valid endpointPass13089_10
theorem atomReplay13089 : Numerics.SpanFeatureBounds (atomOwner ⟨13089,by decide⟩) (atomSpan ⟨13089,by decide⟩) (atomLeft ⟨13089,by decide⟩) (atomRight ⟨13089,by decide⟩) := by
  have hs : atomSpan ⟨13089,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13089,by decide⟩ = (⟨1369997,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13089,by decide⟩ = (⟨405979,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13089_0_0j0
  · exact n13089_0_0j1
  · exact n13089_0_0j2
  · exact n13089_0_0j3
  · exact n13089_0_0j4
  · exact n13089_0_0j5
  · exact n13089_0_0j6
  · exact n13089_0_0j7
  · exact n13089_0_0j8
  · exact n13089_0_0j9
  · exact n13089_0_0j10
private theorem n13090_0_0j0 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t0
private theorem n13090_0_0j1 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t1
private theorem n13090_0_0j2 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t2
private theorem n13090_0_0j3 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t3
private theorem n13090_0_0j5 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t5
private theorem n13090_0_0j6 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13090_0_0v (fun _ => activeSpan198) n13090_0_0t6
private theorem n13090_0_0j7 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t7
private theorem n13090_0_0j8 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t8
private theorem n13090_0_0j9 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13090_0_0v (by simp) n13090_0_0t9
private theorem n13090_0_0j4 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13090_valid endpointValue13091_valid endpointPass13090_4
private theorem n13090_0_0j10 : SpanFeatureComponent (atomOwner ⟨13090,by decide⟩) 198 (⟨405979,409600,by decide,by decide⟩ : ℚ) (⟨5353,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13090_valid endpointValue13091_valid endpointPass13090_10
theorem atomReplay13090 : Numerics.SpanFeatureBounds (atomOwner ⟨13090,by decide⟩) (atomSpan ⟨13090,by decide⟩) (atomLeft ⟨13090,by decide⟩) (atomRight ⟨13090,by decide⟩) := by
  have hs : atomSpan ⟨13090,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13090,by decide⟩ = (⟨405979,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13090,by decide⟩ = (⟨5353,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13090_0_0j0
  · exact n13090_0_0j1
  · exact n13090_0_0j2
  · exact n13090_0_0j3
  · exact n13090_0_0j4
  · exact n13090_0_0j5
  · exact n13090_0_0j6
  · exact n13090_0_0j7
  · exact n13090_0_0j8
  · exact n13090_0_0j9
  · exact n13090_0_0j10
private theorem n13091_0_0j0 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t0
private theorem n13091_0_0j1 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t1
private theorem n13091_0_0j2 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t2
private theorem n13091_0_0j3 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t3
private theorem n13091_0_0j5 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t5
private theorem n13091_0_0j6 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13091_0_0v (fun _ => activeSpan198) n13091_0_0t6
private theorem n13091_0_0j7 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t7
private theorem n13091_0_0j8 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t8
private theorem n13091_0_0j9 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13091_0_0v (by simp) n13091_0_0t9
private theorem n13091_0_0j4 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13091_valid endpointValue13092_valid endpointPass13091_4
private theorem n13091_0_0j10 : SpanFeatureComponent (atomOwner ⟨13091,by decide⟩) 198 (⟨5353,5400,by decide,by decide⟩ : ℚ) (⟨10964503,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13091_valid endpointValue13092_valid endpointPass13091_10
theorem atomReplay13091 : Numerics.SpanFeatureBounds (atomOwner ⟨13091,by decide⟩) (atomSpan ⟨13091,by decide⟩) (atomLeft ⟨13091,by decide⟩) (atomRight ⟨13091,by decide⟩) := by
  have hs : atomSpan ⟨13091,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13091,by decide⟩ = (⟨5353,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13091,by decide⟩ = (⟨10964503,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13091_0_0j0
  · exact n13091_0_0j1
  · exact n13091_0_0j2
  · exact n13091_0_0j3
  · exact n13091_0_0j4
  · exact n13091_0_0j5
  · exact n13091_0_0j6
  · exact n13091_0_0j7
  · exact n13091_0_0j8
  · exact n13091_0_0j9
  · exact n13091_0_0j10
private theorem n13092_0_0j0 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t0
private theorem n13092_0_0j1 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t1
private theorem n13092_0_0j2 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t2
private theorem n13092_0_0j3 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t3
private theorem n13092_0_0j5 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t5
private theorem n13092_0_0j6 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13092_0_0v (fun _ => activeSpan198) n13092_0_0t6
private theorem n13092_0_0j7 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t7
private theorem n13092_0_0j8 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t8
private theorem n13092_0_0j9 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13092_0_0v (by simp) n13092_0_0t9
private theorem n13092_0_0j4 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13092_valid endpointValue13093_valid endpointPass13092_4
private theorem n13092_0_0j10 : SpanFeatureComponent (atomOwner ⟨13092,by decide⟩) 198 (⟨10964503,11059200,by decide,by decide⟩ : ℚ) (⟨50769,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13092_valid endpointValue13093_valid endpointPass13092_10
theorem atomReplay13092 : Numerics.SpanFeatureBounds (atomOwner ⟨13092,by decide⟩) (atomSpan ⟨13092,by decide⟩) (atomLeft ⟨13092,by decide⟩) (atomRight ⟨13092,by decide⟩) := by
  have hs : atomSpan ⟨13092,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13092,by decide⟩ = (⟨10964503,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13092,by decide⟩ = (⟨50769,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13092_0_0j0
  · exact n13092_0_0j1
  · exact n13092_0_0j2
  · exact n13092_0_0j3
  · exact n13092_0_0j4
  · exact n13092_0_0j5
  · exact n13092_0_0j6
  · exact n13092_0_0j7
  · exact n13092_0_0j8
  · exact n13092_0_0j9
  · exact n13092_0_0j10
private theorem n13093_0_0j0 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t0
private theorem n13093_0_0j1 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t1
private theorem n13093_0_0j2 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t2
private theorem n13093_0_0j3 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t3
private theorem n13093_0_0j5 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t5
private theorem n13093_0_0j6 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13093_0_0v (fun _ => activeSpan198) n13093_0_0t6
private theorem n13093_0_0j7 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t7
private theorem n13093_0_0j8 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t8
private theorem n13093_0_0j9 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13093_0_0v (by simp) n13093_0_0t9
private theorem n13093_0_0j4 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13093_valid endpointValue13094_valid endpointPass13093_4
private theorem n13093_0_0j10 : SpanFeatureComponent (atomOwner ⟨13093,by decide⟩) 198 (⟨50769,51200,by decide,by decide⟩ : ℚ) (⟨87735347,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13093_valid endpointValue13094_valid endpointPass13093_10
theorem atomReplay13093 : Numerics.SpanFeatureBounds (atomOwner ⟨13093,by decide⟩) (atomSpan ⟨13093,by decide⟩) (atomLeft ⟨13093,by decide⟩) (atomRight ⟨13093,by decide⟩) := by
  have hs : atomSpan ⟨13093,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13093,by decide⟩ = (⟨50769,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13093,by decide⟩ = (⟨87735347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13093_0_0j0
  · exact n13093_0_0j1
  · exact n13093_0_0j2
  · exact n13093_0_0j3
  · exact n13093_0_0j4
  · exact n13093_0_0j5
  · exact n13093_0_0j6
  · exact n13093_0_0j7
  · exact n13093_0_0j8
  · exact n13093_0_0j9
  · exact n13093_0_0j10
private theorem n13094_0_0j0 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t0
private theorem n13094_0_0j1 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t1
private theorem n13094_0_0j2 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t2
private theorem n13094_0_0j3 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t3
private theorem n13094_0_0j5 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t5
private theorem n13094_0_0j6 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13094_0_0v (fun _ => activeSpan198) n13094_0_0t6
private theorem n13094_0_0j7 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t7
private theorem n13094_0_0j8 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t8
private theorem n13094_0_0j9 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13094_0_0v (by simp) n13094_0_0t9
private theorem n13094_0_0j4 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13094_valid endpointValue13095_valid endpointPass13094_4
private theorem n13094_0_0j10 : SpanFeatureComponent (atomOwner ⟨13094,by decide⟩) 198 (⟨87735347,88473600,by decide,by decide⟩ : ℚ) (⟨10967741,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13094_valid endpointValue13095_valid endpointPass13094_10
theorem atomReplay13094 : Numerics.SpanFeatureBounds (atomOwner ⟨13094,by decide⟩) (atomSpan ⟨13094,by decide⟩) (atomLeft ⟨13094,by decide⟩) (atomRight ⟨13094,by decide⟩) := by
  have hs : atomSpan ⟨13094,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13094,by decide⟩ = (⟨87735347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13094,by decide⟩ = (⟨10967741,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13094_0_0j0
  · exact n13094_0_0j1
  · exact n13094_0_0j2
  · exact n13094_0_0j3
  · exact n13094_0_0j4
  · exact n13094_0_0j5
  · exact n13094_0_0j6
  · exact n13094_0_0j7
  · exact n13094_0_0j8
  · exact n13094_0_0j9
  · exact n13094_0_0j10
private theorem n13095_0_0j0 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t0
private theorem n13095_0_0j1 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t1
private theorem n13095_0_0j2 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t2
private theorem n13095_0_0j3 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t3
private theorem n13095_0_0j5 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t5
private theorem n13095_0_0j6 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13095_0_0v (fun _ => activeSpan198) n13095_0_0t6
private theorem n13095_0_0j7 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t7
private theorem n13095_0_0j8 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t8
private theorem n13095_0_0j9 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13095_0_0v (by simp) n13095_0_0t9
private theorem n13095_0_0j4 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13095_valid endpointValue13096_valid endpointPass13095_4
private theorem n13095_0_0j10 : SpanFeatureComponent (atomOwner ⟨13095,by decide⟩) 198 (⟨10967741,11059200,by decide,by decide⟩ : ℚ) (⟨3249947,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13095_valid endpointValue13096_valid endpointPass13095_10
theorem atomReplay13095 : Numerics.SpanFeatureBounds (atomOwner ⟨13095,by decide⟩) (atomSpan ⟨13095,by decide⟩) (atomLeft ⟨13095,by decide⟩) (atomRight ⟨13095,by decide⟩) := by
  have hs : atomSpan ⟨13095,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13095,by decide⟩ = (⟨10967741,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13095,by decide⟩ = (⟨3249947,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13095_0_0j0
  · exact n13095_0_0j1
  · exact n13095_0_0j2
  · exact n13095_0_0j3
  · exact n13095_0_0j4
  · exact n13095_0_0j5
  · exact n13095_0_0j6
  · exact n13095_0_0j7
  · exact n13095_0_0j8
  · exact n13095_0_0j9
  · exact n13095_0_0j10
private theorem n13096_0_0j0 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t0
private theorem n13096_0_0j1 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t1
private theorem n13096_0_0j2 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t2
private theorem n13096_0_0j3 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t3
private theorem n13096_0_0j5 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t5
private theorem n13096_0_0j6 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13096_0_0v (fun _ => activeSpan198) n13096_0_0t6
private theorem n13096_0_0j7 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t7
private theorem n13096_0_0j8 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t8
private theorem n13096_0_0j9 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13096_0_0v (by simp) n13096_0_0t9
private theorem n13096_0_0j4 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13096_valid endpointValue13097_valid endpointPass13096_4
private theorem n13096_0_0j10 : SpanFeatureComponent (atomOwner ⟨13096,by decide⟩) 198 (⟨3249947,3276800,by decide,by decide⟩ : ℚ) (⟨171397,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13096_valid endpointValue13097_valid endpointPass13096_10
theorem atomReplay13096 : Numerics.SpanFeatureBounds (atomOwner ⟨13096,by decide⟩) (atomSpan ⟨13096,by decide⟩) (atomLeft ⟨13096,by decide⟩) (atomRight ⟨13096,by decide⟩) := by
  have hs : atomSpan ⟨13096,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13096,by decide⟩ = (⟨3249947,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13096,by decide⟩ = (⟨171397,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13096_0_0j0
  · exact n13096_0_0j1
  · exact n13096_0_0j2
  · exact n13096_0_0j3
  · exact n13096_0_0j4
  · exact n13096_0_0j5
  · exact n13096_0_0j6
  · exact n13096_0_0j7
  · exact n13096_0_0j8
  · exact n13096_0_0j9
  · exact n13096_0_0j10
private theorem n13097_0_0j0 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t0
private theorem n13097_0_0j1 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t1
private theorem n13097_0_0j2 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t2
private theorem n13097_0_0j3 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t3
private theorem n13097_0_0j5 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t5
private theorem n13097_0_0j6 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13097_0_0v (fun _ => activeSpan198) n13097_0_0t6
private theorem n13097_0_0j7 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t7
private theorem n13097_0_0j8 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t8
private theorem n13097_0_0j9 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13097_0_0v (by simp) n13097_0_0t9
private theorem n13097_0_0j4 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13097_valid endpointValue13098_valid endpointPass13097_4
private theorem n13097_0_0j10 : SpanFeatureComponent (atomOwner ⟨13097,by decide⟩) 198 (⟨171397,172800,by decide,by decide⟩ : ℚ) (⟨87762007,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13097_valid endpointValue13098_valid endpointPass13097_10
theorem atomReplay13097 : Numerics.SpanFeatureBounds (atomOwner ⟨13097,by decide⟩) (atomSpan ⟨13097,by decide⟩) (atomLeft ⟨13097,by decide⟩) (atomRight ⟨13097,by decide⟩) := by
  have hs : atomSpan ⟨13097,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13097,by decide⟩ = (⟨171397,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13097,by decide⟩ = (⟨87762007,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13097_0_0j0
  · exact n13097_0_0j1
  · exact n13097_0_0j2
  · exact n13097_0_0j3
  · exact n13097_0_0j4
  · exact n13097_0_0j5
  · exact n13097_0_0j6
  · exact n13097_0_0j7
  · exact n13097_0_0j8
  · exact n13097_0_0j9
  · exact n13097_0_0j10
private theorem n13098_0_0j0 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t0
private theorem n13098_0_0j1 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t1
private theorem n13098_0_0j2 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t2
private theorem n13098_0_0j3 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t3
private theorem n13098_0_0j5 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t5
private theorem n13098_0_0j6 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13098_0_0v (fun _ => activeSpan198) n13098_0_0t6
private theorem n13098_0_0j7 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t7
private theorem n13098_0_0j8 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t8
private theorem n13098_0_0j9 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13098_0_0v (by simp) n13098_0_0t9
private theorem n13098_0_0j4 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13098_valid endpointValue13099_valid endpointPass13098_4
private theorem n13098_0_0j10 : SpanFeatureComponent (atomOwner ⟨13098,by decide⟩) 198 (⟨87762007,88473600,by decide,by decide⟩ : ℚ) (⟨406337,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13098_valid endpointValue13099_valid endpointPass13098_10
theorem atomReplay13098 : Numerics.SpanFeatureBounds (atomOwner ⟨13098,by decide⟩) (atomSpan ⟨13098,by decide⟩) (atomLeft ⟨13098,by decide⟩) (atomRight ⟨13098,by decide⟩) := by
  have hs : atomSpan ⟨13098,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13098,by decide⟩ = (⟨87762007,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13098,by decide⟩ = (⟨406337,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13098_0_0j0
  · exact n13098_0_0j1
  · exact n13098_0_0j2
  · exact n13098_0_0j3
  · exact n13098_0_0j4
  · exact n13098_0_0j5
  · exact n13098_0_0j6
  · exact n13098_0_0j7
  · exact n13098_0_0j8
  · exact n13098_0_0j9
  · exact n13098_0_0j10
private theorem n13099_0_0j0 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t0
private theorem n13099_0_0j1 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t1
private theorem n13099_0_0j2 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t2
private theorem n13099_0_0j3 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t3
private theorem n13099_0_0j5 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t5
private theorem n13099_0_0j6 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13099_0_0v (fun _ => activeSpan198) n13099_0_0t6
private theorem n13099_0_0j7 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t7
private theorem n13099_0_0j8 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t8
private theorem n13099_0_0j9 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13099_0_0v (by simp) n13099_0_0t9
private theorem n13099_0_0j4 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13099_valid endpointValue13100_valid endpointPass13099_4
private theorem n13099_0_0j10 : SpanFeatureComponent (atomOwner ⟨13099,by decide⟩) 198 (⟨406337,409600,by decide,by decide⟩ : ℚ) (⟨87775613,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13099_valid endpointValue13100_valid endpointPass13099_10
theorem atomReplay13099 : Numerics.SpanFeatureBounds (atomOwner ⟨13099,by decide⟩) (atomSpan ⟨13099,by decide⟩) (atomLeft ⟨13099,by decide⟩) (atomRight ⟨13099,by decide⟩) := by
  have hs : atomSpan ⟨13099,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13099,by decide⟩ = (⟨406337,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13099,by decide⟩ = (⟨87775613,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13099_0_0j0
  · exact n13099_0_0j1
  · exact n13099_0_0j2
  · exact n13099_0_0j3
  · exact n13099_0_0j4
  · exact n13099_0_0j5
  · exact n13099_0_0j6
  · exact n13099_0_0j7
  · exact n13099_0_0j8
  · exact n13099_0_0j9
  · exact n13099_0_0j10
private theorem n13100_0_0j0 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t0
private theorem n13100_0_0j1 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t1
private theorem n13100_0_0j2 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t2
private theorem n13100_0_0j3 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t3
private theorem n13100_0_0j5 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t5
private theorem n13100_0_0j6 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13100_0_0v (fun _ => activeSpan198) n13100_0_0t6
private theorem n13100_0_0j7 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t7
private theorem n13100_0_0j8 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t8
private theorem n13100_0_0j9 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13100_0_0v (by simp) n13100_0_0t9
private theorem n13100_0_0j4 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13100_valid endpointValue13101_valid endpointPass13100_4
private theorem n13100_0_0j10 : SpanFeatureComponent (atomOwner ⟨13100,by decide⟩) 198 (⟨87775613,88473600,by decide,by decide⟩ : ℚ) (⟨1371601,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13100_valid endpointValue13101_valid endpointPass13100_10
theorem atomReplay13100 : Numerics.SpanFeatureBounds (atomOwner ⟨13100,by decide⟩) (atomSpan ⟨13100,by decide⟩) (atomLeft ⟨13100,by decide⟩) (atomRight ⟨13100,by decide⟩) := by
  have hs : atomSpan ⟨13100,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13100,by decide⟩ = (⟨87775613,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13100,by decide⟩ = (⟨1371601,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13100_0_0j0
  · exact n13100_0_0j1
  · exact n13100_0_0j2
  · exact n13100_0_0j3
  · exact n13100_0_0j4
  · exact n13100_0_0j5
  · exact n13100_0_0j6
  · exact n13100_0_0j7
  · exact n13100_0_0j8
  · exact n13100_0_0j9
  · exact n13100_0_0j10
private theorem n13101_0_0j0 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t0
private theorem n13101_0_0j1 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t1
private theorem n13101_0_0j2 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t2
private theorem n13101_0_0j3 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t3
private theorem n13101_0_0j5 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t5
private theorem n13101_0_0j6 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13101_0_0v (fun _ => activeSpan198) n13101_0_0t6
private theorem n13101_0_0j7 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t7
private theorem n13101_0_0j8 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t8
private theorem n13101_0_0j9 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13101_0_0v (by simp) n13101_0_0t9
private theorem n13101_0_0j4 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13101_valid endpointValue13102_valid endpointPass13101_4
private theorem n13101_0_0j10 : SpanFeatureComponent (atomOwner ⟨13101,by decide⟩) 198 (⟨1371601,1382400,by decide,by decide⟩ : ℚ) (⟨3251457,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13101_valid endpointValue13102_valid endpointPass13101_10
theorem atomReplay13101 : Numerics.SpanFeatureBounds (atomOwner ⟨13101,by decide⟩) (atomSpan ⟨13101,by decide⟩) (atomLeft ⟨13101,by decide⟩) (atomRight ⟨13101,by decide⟩) := by
  have hs : atomSpan ⟨13101,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13101,by decide⟩ = (⟨1371601,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13101,by decide⟩ = (⟨3251457,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13101_0_0j0
  · exact n13101_0_0j1
  · exact n13101_0_0j2
  · exact n13101_0_0j3
  · exact n13101_0_0j4
  · exact n13101_0_0j5
  · exact n13101_0_0j6
  · exact n13101_0_0j7
  · exact n13101_0_0j8
  · exact n13101_0_0j9
  · exact n13101_0_0j10
private theorem n13102_0_0j0 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t0
private theorem n13102_0_0j1 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t1
private theorem n13102_0_0j2 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t2
private theorem n13102_0_0j3 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t3
private theorem n13102_0_0j5 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t5
private theorem n13102_0_0j6 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13102_0_0v (fun _ => activeSpan198) n13102_0_0t6
private theorem n13102_0_0j7 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t7
private theorem n13102_0_0j8 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t8
private theorem n13102_0_0j9 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13102_0_0v (by simp) n13102_0_0t9
private theorem n13102_0_0j4 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13102_valid endpointValue13103_valid endpointPass13102_4
private theorem n13102_0_0j10 : SpanFeatureComponent (atomOwner ⟨13102,by decide⟩) 198 (⟨3251457,3276800,by decide,by decide⟩ : ℚ) (⟨10974529,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13102_valid endpointValue13103_valid endpointPass13102_10
theorem atomReplay13102 : Numerics.SpanFeatureBounds (atomOwner ⟨13102,by decide⟩) (atomSpan ⟨13102,by decide⟩) (atomLeft ⟨13102,by decide⟩) (atomRight ⟨13102,by decide⟩) := by
  have hs : atomSpan ⟨13102,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13102,by decide⟩ = (⟨3251457,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13102,by decide⟩ = (⟨10974529,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13102_0_0j0
  · exact n13102_0_0j1
  · exact n13102_0_0j2
  · exact n13102_0_0j3
  · exact n13102_0_0j4
  · exact n13102_0_0j5
  · exact n13102_0_0j6
  · exact n13102_0_0j7
  · exact n13102_0_0j8
  · exact n13102_0_0j9
  · exact n13102_0_0j10
private theorem n13103_0_0j0 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t0
private theorem n13103_0_0j1 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t1
private theorem n13103_0_0j2 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t2
private theorem n13103_0_0j3 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t3
private theorem n13103_0_0j5 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t5
private theorem n13103_0_0j6 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13103_0_0v (fun _ => activeSpan198) n13103_0_0t6
private theorem n13103_0_0j7 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t7
private theorem n13103_0_0j8 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t8
private theorem n13103_0_0j9 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13103_0_0v (by simp) n13103_0_0t9
private theorem n13103_0_0j4 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13103_valid endpointValue13104_valid endpointPass13103_4
private theorem n13103_0_0j10 : SpanFeatureComponent (atomOwner ⟨13103,by decide⟩) 198 (⟨10974529,11059200,by decide,by decide⟩ : ℚ) (⟨87803137,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13103_valid endpointValue13104_valid endpointPass13103_10
theorem atomReplay13103 : Numerics.SpanFeatureBounds (atomOwner ⟨13103,by decide⟩) (atomSpan ⟨13103,by decide⟩) (atomLeft ⟨13103,by decide⟩) (atomRight ⟨13103,by decide⟩) := by
  have hs : atomSpan ⟨13103,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13103,by decide⟩ = (⟨10974529,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13103,by decide⟩ = (⟨87803137,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13103_0_0j0
  · exact n13103_0_0j1
  · exact n13103_0_0j2
  · exact n13103_0_0j3
  · exact n13103_0_0j4
  · exact n13103_0_0j5
  · exact n13103_0_0j6
  · exact n13103_0_0j7
  · exact n13103_0_0j8
  · exact n13103_0_0j9
  · exact n13103_0_0j10
private theorem n13104_0_0j0 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t0
private theorem n13104_0_0j1 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t1
private theorem n13104_0_0j2 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t2
private theorem n13104_0_0j3 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t3
private theorem n13104_0_0j5 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t5
private theorem n13104_0_0j6 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13104_0_0v (fun _ => activeSpan198) n13104_0_0t6
private theorem n13104_0_0j7 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t7
private theorem n13104_0_0j8 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t8
private theorem n13104_0_0j9 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13104_0_0v (by simp) n13104_0_0t9
private theorem n13104_0_0j4 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13104_valid endpointValue13105_valid endpointPass13104_4
private theorem n13104_0_0j10 : SpanFeatureComponent (atomOwner ⟨13104,by decide⟩) 198 (⟨87803137,88473600,by decide,by decide⟩ : ℚ) (⟨397,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13104_valid endpointValue13105_valid endpointPass13104_10
theorem atomReplay13104 : Numerics.SpanFeatureBounds (atomOwner ⟨13104,by decide⟩) (atomSpan ⟨13104,by decide⟩) (atomLeft ⟨13104,by decide⟩) (atomRight ⟨13104,by decide⟩) := by
  have hs : atomSpan ⟨13104,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13104,by decide⟩ = (⟨87803137,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13104,by decide⟩ = (⟨397,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13104_0_0j0
  · exact n13104_0_0j1
  · exact n13104_0_0j2
  · exact n13104_0_0j3
  · exact n13104_0_0j4
  · exact n13104_0_0j5
  · exact n13104_0_0j6
  · exact n13104_0_0j7
  · exact n13104_0_0j8
  · exact n13104_0_0j9
  · exact n13104_0_0j10
private theorem n13105_0_0j0 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t0
private theorem n13105_0_0j1 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t1
private theorem n13105_0_0j2 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t2
private theorem n13105_0_0j3 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t3
private theorem n13105_0_0j5 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t5
private theorem n13105_0_0j6 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13105_0_0v (fun _ => activeSpan198) n13105_0_0t6
private theorem n13105_0_0j7 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t7
private theorem n13105_0_0j8 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t8
private theorem n13105_0_0j9 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13105_0_0v (by simp) n13105_0_0t9
private theorem n13105_0_0j4 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13105_valid endpointValue13106_valid endpointPass13105_4
private theorem n13105_0_0j10 : SpanFeatureComponent (atomOwner ⟨13105,by decide⟩) 198 (⟨397,400,by decide,by decide⟩ : ℚ) (⟨87816959,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13105_valid endpointValue13106_valid endpointPass13105_10
theorem atomReplay13105 : Numerics.SpanFeatureBounds (atomOwner ⟨13105,by decide⟩) (atomSpan ⟨13105,by decide⟩) (atomLeft ⟨13105,by decide⟩) (atomRight ⟨13105,by decide⟩) := by
  have hs : atomSpan ⟨13105,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13105,by decide⟩ = (⟨397,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13105,by decide⟩ = (⟨87816959,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13105_0_0j0
  · exact n13105_0_0j1
  · exact n13105_0_0j2
  · exact n13105_0_0j3
  · exact n13105_0_0j4
  · exact n13105_0_0j5
  · exact n13105_0_0j6
  · exact n13105_0_0j7
  · exact n13105_0_0j8
  · exact n13105_0_0j9
  · exact n13105_0_0j10
private theorem n13106_0_0j0 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t0
private theorem n13106_0_0j1 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t1
private theorem n13106_0_0j2 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t2
private theorem n13106_0_0j3 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t3
private theorem n13106_0_0j5 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t5
private theorem n13106_0_0j6 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13106_0_0v (fun _ => activeSpan198) n13106_0_0t6
private theorem n13106_0_0j7 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t7
private theorem n13106_0_0j8 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t8
private theorem n13106_0_0j9 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13106_0_0v (by simp) n13106_0_0t9
private theorem n13106_0_0j4 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13106_valid endpointValue13107_valid endpointPass13106_4
private theorem n13106_0_0j10 : SpanFeatureComponent (atomOwner ⟨13106,by decide⟩) 198 (⟨87816959,88473600,by decide,by decide⟩ : ℚ) (⟨10977983,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13106_valid endpointValue13107_valid endpointPass13106_10
theorem atomReplay13106 : Numerics.SpanFeatureBounds (atomOwner ⟨13106,by decide⟩) (atomSpan ⟨13106,by decide⟩) (atomLeft ⟨13106,by decide⟩) (atomRight ⟨13106,by decide⟩) := by
  have hs : atomSpan ⟨13106,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13106,by decide⟩ = (⟨87816959,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13106,by decide⟩ = (⟨10977983,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13106_0_0j0
  · exact n13106_0_0j1
  · exact n13106_0_0j2
  · exact n13106_0_0j3
  · exact n13106_0_0j4
  · exact n13106_0_0j5
  · exact n13106_0_0j6
  · exact n13106_0_0j7
  · exact n13106_0_0j8
  · exact n13106_0_0j9
  · exact n13106_0_0j10
private theorem n13107_0_0j0 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t0
private theorem n13107_0_0j1 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t1
private theorem n13107_0_0j2 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t2
private theorem n13107_0_0j3 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t3
private theorem n13107_0_0j5 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t5
private theorem n13107_0_0j6 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13107_0_0v (fun _ => activeSpan198) n13107_0_0t6
private theorem n13107_0_0j7 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t7
private theorem n13107_0_0j8 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t8
private theorem n13107_0_0j9 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13107_0_0v (by simp) n13107_0_0t9
private theorem n13107_0_0j4 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13107_valid endpointValue13108_valid endpointPass13107_4
private theorem n13107_0_0j10 : SpanFeatureComponent (atomOwner ⟨13107,by decide⟩) 198 (⟨10977983,11059200,by decide,by decide⟩ : ℚ) (⟨702618499,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13107_valid endpointValue13108_valid endpointPass13107_10
theorem atomReplay13107 : Numerics.SpanFeatureBounds (atomOwner ⟨13107,by decide⟩) (atomSpan ⟨13107,by decide⟩) (atomLeft ⟨13107,by decide⟩) (atomRight ⟨13107,by decide⟩) := by
  have hs : atomSpan ⟨13107,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13107,by decide⟩ = (⟨10977983,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13107,by decide⟩ = (⟨702618499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13107_0_0j0
  · exact n13107_0_0j1
  · exact n13107_0_0j2
  · exact n13107_0_0j3
  · exact n13107_0_0j4
  · exact n13107_0_0j5
  · exact n13107_0_0j6
  · exact n13107_0_0j7
  · exact n13107_0_0j8
  · exact n13107_0_0j9
  · exact n13107_0_0j10
private theorem n13108_0_0j0 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t0
private theorem n13108_0_0j1 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t1
private theorem n13108_0_0j2 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t2
private theorem n13108_0_0j3 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t3
private theorem n13108_0_0j5 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t5
private theorem n13108_0_0j6 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13108_0_0v (fun _ => activeSpan198) n13108_0_0t6
private theorem n13108_0_0j7 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t7
private theorem n13108_0_0j8 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t8
private theorem n13108_0_0j9 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13108_0_0v (by simp) n13108_0_0t9
private theorem n13108_0_0j4 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13108_valid endpointValue13109_valid endpointPass13108_4
private theorem n13108_0_0j10 : SpanFeatureComponent (atomOwner ⟨13108,by decide⟩) 198 (⟨702618499,707788800,by decide,by decide⟩ : ℚ) (⟨3252991,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13108_valid endpointValue13109_valid endpointPass13108_10
theorem atomReplay13108 : Numerics.SpanFeatureBounds (atomOwner ⟨13108,by decide⟩) (atomSpan ⟨13108,by decide⟩) (atomLeft ⟨13108,by decide⟩) (atomRight ⟨13108,by decide⟩) := by
  have hs : atomSpan ⟨13108,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13108,by decide⟩ = (⟨702618499,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13108,by decide⟩ = (⟨3252991,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13108_0_0j0
  · exact n13108_0_0j1
  · exact n13108_0_0j2
  · exact n13108_0_0j3
  · exact n13108_0_0j4
  · exact n13108_0_0j5
  · exact n13108_0_0j6
  · exact n13108_0_0j7
  · exact n13108_0_0j8
  · exact n13108_0_0j9
  · exact n13108_0_0j10
private theorem n13109_0_0j0 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t0
private theorem n13109_0_0j1 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t1
private theorem n13109_0_0j2 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t2
private theorem n13109_0_0j3 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t3
private theorem n13109_0_0j5 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t5
private theorem n13109_0_0j6 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13109_0_0v (fun _ => activeSpan198) n13109_0_0t6
private theorem n13109_0_0j7 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t7
private theorem n13109_0_0j8 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t8
private theorem n13109_0_0j9 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13109_0_0v (by simp) n13109_0_0t9
private theorem n13109_0_0j4 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13109_valid endpointValue13110_valid endpointPass13109_4
private theorem n13109_0_0j10 : SpanFeatureComponent (atomOwner ⟨13109,by decide⟩) 198 (⟨3252991,3276800,by decide,by decide⟩ : ℚ) (⟨702673577,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13109_valid endpointValue13110_valid endpointPass13109_10
theorem atomReplay13109 : Numerics.SpanFeatureBounds (atomOwner ⟨13109,by decide⟩) (atomSpan ⟨13109,by decide⟩) (atomLeft ⟨13109,by decide⟩) (atomRight ⟨13109,by decide⟩) := by
  have hs : atomSpan ⟨13109,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13109,by decide⟩ = (⟨3252991,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13109,by decide⟩ = (⟨702673577,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13109_0_0j0
  · exact n13109_0_0j1
  · exact n13109_0_0j2
  · exact n13109_0_0j3
  · exact n13109_0_0j4
  · exact n13109_0_0j5
  · exact n13109_0_0j6
  · exact n13109_0_0j7
  · exact n13109_0_0j8
  · exact n13109_0_0j9
  · exact n13109_0_0j10
private theorem n13110_0_0j0 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t0
private theorem n13110_0_0j1 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t1
private theorem n13110_0_0j2 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t2
private theorem n13110_0_0j3 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t3
private theorem n13110_0_0j5 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t5
private theorem n13110_0_0j6 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13110_0_0v (fun _ => activeSpan198) n13110_0_0t6
private theorem n13110_0_0j7 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t7
private theorem n13110_0_0j8 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t8
private theorem n13110_0_0j9 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13110_0_0v (by simp) n13110_0_0t9
private theorem n13110_0_0j4 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13110_valid endpointValue13111_valid endpointPass13110_4
private theorem n13110_0_0j10 : SpanFeatureComponent (atomOwner ⟨13110,by decide⟩) 198 (⟨702673577,707788800,by decide,by decide⟩ : ℚ) (⟨1372463,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13110_valid endpointValue13111_valid endpointPass13110_10
theorem atomReplay13110 : Numerics.SpanFeatureBounds (atomOwner ⟨13110,by decide⟩) (atomSpan ⟨13110,by decide⟩) (atomLeft ⟨13110,by decide⟩) (atomRight ⟨13110,by decide⟩) := by
  have hs : atomSpan ⟨13110,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13110,by decide⟩ = (⟨702673577,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13110,by decide⟩ = (⟨1372463,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13110_0_0j0
  · exact n13110_0_0j1
  · exact n13110_0_0j2
  · exact n13110_0_0j3
  · exact n13110_0_0j4
  · exact n13110_0_0j5
  · exact n13110_0_0j6
  · exact n13110_0_0j7
  · exact n13110_0_0j8
  · exact n13110_0_0j9
  · exact n13110_0_0j10
private theorem n13111_0_0j0 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t0
private theorem n13111_0_0j1 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t1
private theorem n13111_0_0j2 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t2
private theorem n13111_0_0j3 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t3
private theorem n13111_0_0j5 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t5
private theorem n13111_0_0j6 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13111_0_0v (fun _ => activeSpan198) n13111_0_0t6
private theorem n13111_0_0j7 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t7
private theorem n13111_0_0j8 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t8
private theorem n13111_0_0j9 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13111_0_0v (by simp) n13111_0_0t9
private theorem n13111_0_0j4 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13111_valid endpointValue13112_valid endpointPass13111_4
private theorem n13111_0_0j10 : SpanFeatureComponent (atomOwner ⟨13111,by decide⟩) 198 (⟨1372463,1382400,by decide,by decide⟩ : ℚ) (⟨26026981,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13111_valid endpointValue13112_valid endpointPass13111_10
theorem atomReplay13111 : Numerics.SpanFeatureBounds (atomOwner ⟨13111,by decide⟩) (atomSpan ⟨13111,by decide⟩) (atomLeft ⟨13111,by decide⟩) (atomRight ⟨13111,by decide⟩) := by
  have hs : atomSpan ⟨13111,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13111,by decide⟩ = (⟨1372463,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13111,by decide⟩ = (⟨26026981,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13111_0_0j0
  · exact n13111_0_0j1
  · exact n13111_0_0j2
  · exact n13111_0_0j3
  · exact n13111_0_0j4
  · exact n13111_0_0j5
  · exact n13111_0_0j6
  · exact n13111_0_0j7
  · exact n13111_0_0j8
  · exact n13111_0_0j9
  · exact n13111_0_0j10
private theorem n13112_0_0j0 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t0
private theorem n13112_0_0j1 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t1
private theorem n13112_0_0j2 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t2
private theorem n13112_0_0j3 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t3
private theorem n13112_0_0j5 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t5
private theorem n13112_0_0j6 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13112_0_0v (fun _ => activeSpan198) n13112_0_0t6
private theorem n13112_0_0j7 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t7
private theorem n13112_0_0j8 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t8
private theorem n13112_0_0j9 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13112_0_0v (by simp) n13112_0_0t9
private theorem n13112_0_0j4 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13112_valid endpointValue13113_valid endpointPass13112_4
private theorem n13112_0_0j10 : SpanFeatureComponent (atomOwner ⟨13112,by decide⟩) 198 (⟨26026981,26214400,by decide,by decide⟩ : ℚ) (⟨87844483,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13112_valid endpointValue13113_valid endpointPass13112_10
theorem atomReplay13112 : Numerics.SpanFeatureBounds (atomOwner ⟨13112,by decide⟩) (atomSpan ⟨13112,by decide⟩) (atomLeft ⟨13112,by decide⟩) (atomRight ⟨13112,by decide⟩) := by
  have hs : atomSpan ⟨13112,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13112,by decide⟩ = (⟨26026981,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13112,by decide⟩ = (⟨87844483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13112_0_0j0
  · exact n13112_0_0j1
  · exact n13112_0_0j2
  · exact n13112_0_0j3
  · exact n13112_0_0j4
  · exact n13112_0_0j5
  · exact n13112_0_0j6
  · exact n13112_0_0j7
  · exact n13112_0_0j8
  · exact n13112_0_0j9
  · exact n13112_0_0j10
private theorem n13113_0_0j0 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t0
private theorem n13113_0_0j1 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t1
private theorem n13113_0_0j2 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t2
private theorem n13113_0_0j3 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t3
private theorem n13113_0_0j5 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t5
private theorem n13113_0_0j6 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13113_0_0v (fun _ => activeSpan198) n13113_0_0t6
private theorem n13113_0_0j7 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t7
private theorem n13113_0_0j8 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t8
private theorem n13113_0_0j9 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13113_0_0v (by simp) n13113_0_0t9
private theorem n13113_0_0j4 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13113_valid endpointValue13114_valid endpointPass13113_4
private theorem n13113_0_0j10 : SpanFeatureComponent (atomOwner ⟨13113,by decide⟩) 198 (⟨87844483,88473600,by decide,by decide⟩ : ℚ) (⟨702783181,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13113_valid endpointValue13114_valid endpointPass13113_10
theorem atomReplay13113 : Numerics.SpanFeatureBounds (atomOwner ⟨13113,by decide⟩) (atomSpan ⟨13113,by decide⟩) (atomLeft ⟨13113,by decide⟩) (atomRight ⟨13113,by decide⟩) := by
  have hs : atomSpan ⟨13113,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13113,by decide⟩ = (⟨87844483,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13113,by decide⟩ = (⟨702783181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13113_0_0j0
  · exact n13113_0_0j1
  · exact n13113_0_0j2
  · exact n13113_0_0j3
  · exact n13113_0_0j4
  · exact n13113_0_0j5
  · exact n13113_0_0j6
  · exact n13113_0_0j7
  · exact n13113_0_0j8
  · exact n13113_0_0j9
  · exact n13113_0_0j10
private theorem n13114_0_0j0 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t0
private theorem n13114_0_0j1 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t1
private theorem n13114_0_0j2 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t2
private theorem n13114_0_0j3 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t3
private theorem n13114_0_0j5 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t5
private theorem n13114_0_0j6 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13114_0_0v (fun _ => activeSpan198) n13114_0_0t6
private theorem n13114_0_0j7 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t7
private theorem n13114_0_0j8 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t8
private theorem n13114_0_0j9 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13114_0_0v (by simp) n13114_0_0t9
private theorem n13114_0_0j4 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13114_valid endpointValue13115_valid endpointPass13114_4
private theorem n13114_0_0j10 : SpanFeatureComponent (atomOwner ⟨13114,by decide⟩) 198 (⟨702783181,707788800,by decide,by decide⟩ : ℚ) (⟨406719,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13114_valid endpointValue13115_valid endpointPass13114_10
theorem atomReplay13114 : Numerics.SpanFeatureBounds (atomOwner ⟨13114,by decide⟩) (atomSpan ⟨13114,by decide⟩) (atomLeft ⟨13114,by decide⟩) (atomRight ⟨13114,by decide⟩) := by
  have hs : atomSpan ⟨13114,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13114,by decide⟩ = (⟨702783181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13114,by decide⟩ = (⟨406719,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13114_0_0j0
  · exact n13114_0_0j1
  · exact n13114_0_0j2
  · exact n13114_0_0j3
  · exact n13114_0_0j4
  · exact n13114_0_0j5
  · exact n13114_0_0j6
  · exact n13114_0_0j7
  · exact n13114_0_0j8
  · exact n13114_0_0j9
  · exact n13114_0_0j10
private theorem n13115_0_0j0 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t0
private theorem n13115_0_0j1 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t1
private theorem n13115_0_0j2 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t2
private theorem n13115_0_0j3 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t3
private theorem n13115_0_0j5 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t5
private theorem n13115_0_0j6 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13115_0_0v (fun _ => activeSpan198) n13115_0_0t6
private theorem n13115_0_0j7 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t7
private theorem n13115_0_0j8 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t8
private theorem n13115_0_0j9 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13115_0_0v (by simp) n13115_0_0t9
private theorem n13115_0_0j4 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13115_valid endpointValue13116_valid endpointPass13115_4
private theorem n13115_0_0j10 : SpanFeatureComponent (atomOwner ⟨13115,by decide⟩) 198 (⟨406719,409600,by decide,by decide⟩ : ℚ) (⟨702837611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13115_valid endpointValue13116_valid endpointPass13115_10
theorem atomReplay13115 : Numerics.SpanFeatureBounds (atomOwner ⟨13115,by decide⟩) (atomSpan ⟨13115,by decide⟩) (atomLeft ⟨13115,by decide⟩) (atomRight ⟨13115,by decide⟩) := by
  have hs : atomSpan ⟨13115,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13115,by decide⟩ = (⟨406719,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13115,by decide⟩ = (⟨702837611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13115_0_0j0
  · exact n13115_0_0j1
  · exact n13115_0_0j2
  · exact n13115_0_0j3
  · exact n13115_0_0j4
  · exact n13115_0_0j5
  · exact n13115_0_0j6
  · exact n13115_0_0j7
  · exact n13115_0_0j8
  · exact n13115_0_0j9
  · exact n13115_0_0j10
private theorem n13116_0_0j0 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t0
private theorem n13116_0_0j1 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t1
private theorem n13116_0_0j2 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t2
private theorem n13116_0_0j3 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t3
private theorem n13116_0_0j5 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t5
private theorem n13116_0_0j6 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13116_0_0v (fun _ => activeSpan198) n13116_0_0t6
private theorem n13116_0_0j7 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t7
private theorem n13116_0_0j8 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t8
private theorem n13116_0_0j9 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13116_0_0v (by simp) n13116_0_0t9
private theorem n13116_0_0j4 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13116_valid endpointValue13117_valid endpointPass13116_4
private theorem n13116_0_0j10 : SpanFeatureComponent (atomOwner ⟨13116,by decide⟩) 198 (⟨702837611,707788800,by decide,by decide⟩ : ℚ) (⟨87858089,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13116_valid endpointValue13117_valid endpointPass13116_10
theorem atomReplay13116 : Numerics.SpanFeatureBounds (atomOwner ⟨13116,by decide⟩) (atomSpan ⟨13116,by decide⟩) (atomLeft ⟨13116,by decide⟩) (atomRight ⟨13116,by decide⟩) := by
  have hs : atomSpan ⟨13116,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13116,by decide⟩ = (⟨702837611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13116,by decide⟩ = (⟨87858089,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13116_0_0j0
  · exact n13116_0_0j1
  · exact n13116_0_0j2
  · exact n13116_0_0j3
  · exact n13116_0_0j4
  · exact n13116_0_0j5
  · exact n13116_0_0j6
  · exact n13116_0_0j7
  · exact n13116_0_0j8
  · exact n13116_0_0j9
  · exact n13116_0_0j10
private theorem n13117_0_0j0 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t0
private theorem n13117_0_0j1 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t1
private theorem n13117_0_0j2 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t2
private theorem n13117_0_0j3 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t3
private theorem n13117_0_0j5 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t5
private theorem n13117_0_0j6 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13117_0_0v (fun _ => activeSpan198) n13117_0_0t6
private theorem n13117_0_0j7 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t7
private theorem n13117_0_0j8 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t8
private theorem n13117_0_0j9 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13117_0_0v (by simp) n13117_0_0t9
private theorem n13117_0_0j4 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13117_valid endpointValue13118_valid endpointPass13117_4
private theorem n13117_0_0j10 : SpanFeatureComponent (atomOwner ⟨13117,by decide⟩) 198 (⟨87858089,88473600,by decide,by decide⟩ : ℚ) (⟨26033027,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13117_valid endpointValue13118_valid endpointPass13117_10
theorem atomReplay13117 : Numerics.SpanFeatureBounds (atomOwner ⟨13117,by decide⟩) (atomSpan ⟨13117,by decide⟩) (atomLeft ⟨13117,by decide⟩) (atomRight ⟨13117,by decide⟩) := by
  have hs : atomSpan ⟨13117,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13117,by decide⟩ = (⟨87858089,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13117,by decide⟩ = (⟨26033027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13117_0_0j0
  · exact n13117_0_0j1
  · exact n13117_0_0j2
  · exact n13117_0_0j3
  · exact n13117_0_0j4
  · exact n13117_0_0j5
  · exact n13117_0_0j6
  · exact n13117_0_0j7
  · exact n13117_0_0j8
  · exact n13117_0_0j9
  · exact n13117_0_0j10
private theorem n13118_0_0j0 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t0
private theorem n13118_0_0j1 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t1
private theorem n13118_0_0j2 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t2
private theorem n13118_0_0j3 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t3
private theorem n13118_0_0j5 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t5
private theorem n13118_0_0j6 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13118_0_0v (fun _ => activeSpan198) n13118_0_0t6
private theorem n13118_0_0j7 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t7
private theorem n13118_0_0j8 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t8
private theorem n13118_0_0j9 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13118_0_0v (by simp) n13118_0_0t9
private theorem n13118_0_0j4 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13118_valid endpointValue13119_valid endpointPass13118_4
private theorem n13118_0_0j10 : SpanFeatureComponent (atomOwner ⟨13118,by decide⟩) 198 (⟨26033027,26214400,by decide,by decide⟩ : ℚ) (⟨171611,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13118_valid endpointValue13119_valid endpointPass13118_10
theorem atomReplay13118 : Numerics.SpanFeatureBounds (atomOwner ⟨13118,by decide⟩) (atomSpan ⟨13118,by decide⟩) (atomLeft ⟨13118,by decide⟩) (atomRight ⟨13118,by decide⟩) := by
  have hs : atomSpan ⟨13118,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13118,by decide⟩ = (⟨26033027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13118,by decide⟩ = (⟨171611,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13118_0_0j0
  · exact n13118_0_0j1
  · exact n13118_0_0j2
  · exact n13118_0_0j3
  · exact n13118_0_0j4
  · exact n13118_0_0j5
  · exact n13118_0_0j6
  · exact n13118_0_0j7
  · exact n13118_0_0j8
  · exact n13118_0_0j9
  · exact n13118_0_0j10
private theorem n13119_0_0j0 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t0
private theorem n13119_0_0j1 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t1
private theorem n13119_0_0j2 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t2
private theorem n13119_0_0j3 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t3
private theorem n13119_0_0j5 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t5
private theorem n13119_0_0j6 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13119_0_0v (fun _ => activeSpan198) n13119_0_0t6
private theorem n13119_0_0j7 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t7
private theorem n13119_0_0j8 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t8
private theorem n13119_0_0j9 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13119_0_0v (by simp) n13119_0_0t9
private theorem n13119_0_0j4 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13119_valid endpointValue13120_valid endpointPass13119_4
private theorem n13119_0_0j10 : SpanFeatureComponent (atomOwner ⟨13119,by decide⟩) 198 (⟨171611,172800,by decide,by decide⟩ : ℚ) (⟨702945487,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13119_valid endpointValue13120_valid endpointPass13119_10
theorem atomReplay13119 : Numerics.SpanFeatureBounds (atomOwner ⟨13119,by decide⟩) (atomSpan ⟨13119,by decide⟩) (atomLeft ⟨13119,by decide⟩) (atomRight ⟨13119,by decide⟩) := by
  have hs : atomSpan ⟨13119,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13119,by decide⟩ = (⟨171611,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13119,by decide⟩ = (⟨702945487,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13119_0_0j0
  · exact n13119_0_0j1
  · exact n13119_0_0j2
  · exact n13119_0_0j3
  · exact n13119_0_0j4
  · exact n13119_0_0j5
  · exact n13119_0_0j6
  · exact n13119_0_0j7
  · exact n13119_0_0j8
  · exact n13119_0_0j9
  · exact n13119_0_0j10

theorem replayPart409 : CoversIndices AtomReplayed 13088 13120 := by
  refine coversIndices_of_fin (P := AtomReplayed) 13088 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay13088
  · intro h
    exact atomReplay13089
  · intro h
    exact atomReplay13090
  · intro h
    exact atomReplay13091
  · intro h
    exact atomReplay13092
  · intro h
    exact atomReplay13093
  · intro h
    exact atomReplay13094
  · intro h
    exact atomReplay13095
  · intro h
    exact atomReplay13096
  · intro h
    exact atomReplay13097
  · intro h
    exact atomReplay13098
  · intro h
    exact atomReplay13099
  · intro h
    exact atomReplay13100
  · intro h
    exact atomReplay13101
  · intro h
    exact atomReplay13102
  · intro h
    exact atomReplay13103
  · intro h
    exact atomReplay13104
  · intro h
    exact atomReplay13105
  · intro h
    exact atomReplay13106
  · intro h
    exact atomReplay13107
  · intro h
    exact atomReplay13108
  · intro h
    exact atomReplay13109
  · intro h
    exact atomReplay13110
  · intro h
    exact atomReplay13111
  · intro h
    exact atomReplay13112
  · intro h
    exact atomReplay13113
  · intro h
    exact atomReplay13114
  · intro h
    exact atomReplay13115
  · intro h
    exact atomReplay13116
  · intro h
    exact atomReplay13117
  · intro h
    exact atomReplay13118
  · intro h
    exact atomReplay13119
end Frankl.CertificateFeature
