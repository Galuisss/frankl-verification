import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part322
import Frankl.CertificateFeatureReplay.Part320
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part048
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10304_0_0j0 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t0
private theorem n10304_0_0j1 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t1
private theorem n10304_0_0j2 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t2
private theorem n10304_0_0j3 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t3
private theorem n10304_0_0j5 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t5
private theorem n10304_0_0j6 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10304_0_0v (fun _ => activeSpan136) n10304_0_0t6
private theorem n10304_0_0j7 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t7
private theorem n10304_0_0j8 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t8
private theorem n10304_0_0j9 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10304_0_0v (by simp) n10304_0_0t9
private theorem n10304_0_0j4 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10304_valid endpointValue10305_valid endpointPass10304_4
private theorem n10304_0_0j10 : SpanFeatureComponent (atomOwner ⟨10304,by decide⟩) 136 (⟨484821559,707788800,by decide,by decide⟩ : ℚ) (⟨2244561,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10304_valid endpointValue10305_valid endpointPass10304_10
theorem atomReplay10304 : Numerics.SpanFeatureBounds (atomOwner ⟨10304,by decide⟩) (atomSpan ⟨10304,by decide⟩) (atomLeft ⟨10304,by decide⟩) (atomRight ⟨10304,by decide⟩) := by
  have hs : atomSpan ⟨10304,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10304,by decide⟩ = (⟨484821559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10304,by decide⟩ = (⟨2244561,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10304_0_0j0
  · exact n10304_0_0j1
  · exact n10304_0_0j2
  · exact n10304_0_0j3
  · exact n10304_0_0j4
  · exact n10304_0_0j5
  · exact n10304_0_0j6
  · exact n10304_0_0j7
  · exact n10304_0_0j8
  · exact n10304_0_0j9
  · exact n10304_0_0j10
private theorem n10305_0_0j0 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t0
private theorem n10305_0_0j1 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t1
private theorem n10305_0_0j2 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t2
private theorem n10305_0_0j3 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t3
private theorem n10305_0_0j5 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t5
private theorem n10305_0_0j6 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10305_0_0v (fun _ => activeSpan136) n10305_0_0t6
private theorem n10305_0_0j7 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t7
private theorem n10305_0_0j8 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t8
private theorem n10305_0_0j9 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10305_0_0v (by simp) n10305_0_0t9
private theorem n10305_0_0j4 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10305_valid endpointValue10306_valid endpointPass10305_4
private theorem n10305_0_0j10 : SpanFeatureComponent (atomOwner ⟨10305,by decide⟩) 136 (⟨2244561,3276800,by decide,by decide⟩ : ℚ) (⟨484828253,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10305_valid endpointValue10306_valid endpointPass10305_10
theorem atomReplay10305 : Numerics.SpanFeatureBounds (atomOwner ⟨10305,by decide⟩) (atomSpan ⟨10305,by decide⟩) (atomLeft ⟨10305,by decide⟩) (atomRight ⟨10305,by decide⟩) := by
  have hs : atomSpan ⟨10305,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10305,by decide⟩ = (⟨2244561,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10305,by decide⟩ = (⟨484828253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10305_0_0j0
  · exact n10305_0_0j1
  · exact n10305_0_0j2
  · exact n10305_0_0j3
  · exact n10305_0_0j4
  · exact n10305_0_0j5
  · exact n10305_0_0j6
  · exact n10305_0_0j7
  · exact n10305_0_0j8
  · exact n10305_0_0j9
  · exact n10305_0_0j10
private theorem n10306_0_0j0 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t0
private theorem n10306_0_0j1 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t1
private theorem n10306_0_0j2 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t2
private theorem n10306_0_0j3 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t3
private theorem n10306_0_0j5 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t5
private theorem n10306_0_0j6 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10306_0_0v (fun _ => activeSpan136) n10306_0_0t6
private theorem n10306_0_0j7 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t7
private theorem n10306_0_0j8 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t8
private theorem n10306_0_0j9 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10306_0_0v (by simp) n10306_0_0t9
private theorem n10306_0_0j4 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10306_valid endpointValue10307_valid endpointPass10306_4
private theorem n10306_0_0j10 : SpanFeatureComponent (atomOwner ⟨10306,by decide⟩) 136 (⟨484828253,707788800,by decide,by decide⟩ : ℚ) (⟨7575481,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10306_valid endpointValue10307_valid endpointPass10306_10
theorem atomReplay10306 : Numerics.SpanFeatureBounds (atomOwner ⟨10306,by decide⟩) (atomSpan ⟨10306,by decide⟩) (atomLeft ⟨10306,by decide⟩) (atomRight ⟨10306,by decide⟩) := by
  have hs : atomSpan ⟨10306,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10306,by decide⟩ = (⟨484828253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10306,by decide⟩ = (⟨7575481,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10306_0_0j0
  · exact n10306_0_0j1
  · exact n10306_0_0j2
  · exact n10306_0_0j3
  · exact n10306_0_0j4
  · exact n10306_0_0j5
  · exact n10306_0_0j6
  · exact n10306_0_0j7
  · exact n10306_0_0j8
  · exact n10306_0_0j9
  · exact n10306_0_0j10
private theorem n10307_0_0j0 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t0
private theorem n10307_0_0j1 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t1
private theorem n10307_0_0j2 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t2
private theorem n10307_0_0j3 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t3
private theorem n10307_0_0j5 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t5
private theorem n10307_0_0j6 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10307_0_0v (fun _ => activeSpan136) n10307_0_0t6
private theorem n10307_0_0j7 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t7
private theorem n10307_0_0j8 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t8
private theorem n10307_0_0j9 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10307_0_0v (by simp) n10307_0_0t9
private theorem n10307_0_0j4 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10307_valid endpointValue10308_valid endpointPass10307_4
private theorem n10307_0_0j10 : SpanFeatureComponent (atomOwner ⟨10307,by decide⟩) 136 (⟨7575481,11059200,by decide,by decide⟩ : ℚ) (⟨137,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10307_valid endpointValue10308_valid endpointPass10307_10
theorem atomReplay10307 : Numerics.SpanFeatureBounds (atomOwner ⟨10307,by decide⟩) (atomSpan ⟨10307,by decide⟩) (atomLeft ⟨10307,by decide⟩) (atomRight ⟨10307,by decide⟩) := by
  have hs : atomSpan ⟨10307,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10307,by decide⟩ = (⟨7575481,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10307,by decide⟩ = (⟨137,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10307_0_0j0
  · exact n10307_0_0j1
  · exact n10307_0_0j2
  · exact n10307_0_0j3
  · exact n10307_0_0j4
  · exact n10307_0_0j5
  · exact n10307_0_0j6
  · exact n10307_0_0j7
  · exact n10307_0_0j8
  · exact n10307_0_0j9
  · exact n10307_0_0j10
private theorem n10308_0_0j0 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t0
private theorem n10308_0_0j1 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t1
private theorem n10308_0_0j2 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t2
private theorem n10308_0_0j3 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t3
private theorem n10308_0_0j5 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t5
private theorem n10308_0_0j6 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10308_0_0v (fun _ => activeSpan137) n10308_0_0t6
private theorem n10308_0_0j7 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t7
private theorem n10308_0_0j8 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t8
private theorem n10308_0_0j9 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10308_0_0v (by simp) n10308_0_0t9
private theorem n10308_0_0j4 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10308_valid endpointValue10309_valid endpointPass10308_4
private theorem n10308_0_0j10 : SpanFeatureComponent (atomOwner ⟨10308,by decide⟩) 137 (⟨137,200,by decide,by decide⟩ : ℚ) (⟨7575623,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10308_valid endpointValue10309_valid endpointPass10308_10
theorem atomReplay10308 : Numerics.SpanFeatureBounds (atomOwner ⟨10308,by decide⟩) (atomSpan ⟨10308,by decide⟩) (atomLeft ⟨10308,by decide⟩) (atomRight ⟨10308,by decide⟩) := by
  have hs : atomSpan ⟨10308,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10308,by decide⟩ = (⟨137,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10308,by decide⟩ = (⟨7575623,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10308_0_0j0
  · exact n10308_0_0j1
  · exact n10308_0_0j2
  · exact n10308_0_0j3
  · exact n10308_0_0j4
  · exact n10308_0_0j5
  · exact n10308_0_0j6
  · exact n10308_0_0j7
  · exact n10308_0_0j8
  · exact n10308_0_0j9
  · exact n10308_0_0j10
private theorem n10309_0_0j0 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t0
private theorem n10309_0_0j1 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t1
private theorem n10309_0_0j2 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t2
private theorem n10309_0_0j3 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t3
private theorem n10309_0_0j5 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t5
private theorem n10309_0_0j6 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10309_0_0v (fun _ => activeSpan137) n10309_0_0t6
private theorem n10309_0_0j7 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t7
private theorem n10309_0_0j8 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t8
private theorem n10309_0_0j9 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10309_0_0v (by simp) n10309_0_0t9
private theorem n10309_0_0j4 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10309_valid endpointValue10310_valid endpointPass10309_4
private theorem n10309_0_0j10 : SpanFeatureComponent (atomOwner ⟨10309,by decide⟩) 137 (⟨7575623,11059200,by decide,by decide⟩ : ℚ) (⟨484842403,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10309_valid endpointValue10310_valid endpointPass10309_10
theorem atomReplay10309 : Numerics.SpanFeatureBounds (atomOwner ⟨10309,by decide⟩) (atomSpan ⟨10309,by decide⟩) (atomLeft ⟨10309,by decide⟩) (atomRight ⟨10309,by decide⟩) := by
  have hs : atomSpan ⟨10309,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10309,by decide⟩ = (⟨7575623,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10309,by decide⟩ = (⟨484842403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10309_0_0j0
  · exact n10309_0_0j1
  · exact n10309_0_0j2
  · exact n10309_0_0j3
  · exact n10309_0_0j4
  · exact n10309_0_0j5
  · exact n10309_0_0j6
  · exact n10309_0_0j7
  · exact n10309_0_0j8
  · exact n10309_0_0j9
  · exact n10309_0_0j10
private theorem n10310_0_0j0 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t0
private theorem n10310_0_0j1 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t1
private theorem n10310_0_0j2 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t2
private theorem n10310_0_0j3 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t3
private theorem n10310_0_0j5 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t5
private theorem n10310_0_0j6 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10310_0_0v (fun _ => activeSpan137) n10310_0_0t6
private theorem n10310_0_0j7 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t7
private theorem n10310_0_0j8 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t8
private theorem n10310_0_0j9 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10310_0_0v (by simp) n10310_0_0t9
private theorem n10310_0_0j4 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10310_valid endpointValue10311_valid endpointPass10310_4
private theorem n10310_0_0j10 : SpanFeatureComponent (atomOwner ⟨10310,by decide⟩) 137 (⟨484842403,707788800,by decide,by decide⟩ : ℚ) (⟨448931,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10310_valid endpointValue10311_valid endpointPass10310_10
theorem atomReplay10310 : Numerics.SpanFeatureBounds (atomOwner ⟨10310,by decide⟩) (atomSpan ⟨10310,by decide⟩) (atomLeft ⟨10310,by decide⟩) (atomRight ⟨10310,by decide⟩) := by
  have hs : atomSpan ⟨10310,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10310,by decide⟩ = (⟨484842403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10310,by decide⟩ = (⟨448931,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10310_0_0j0
  · exact n10310_0_0j1
  · exact n10310_0_0j2
  · exact n10310_0_0j3
  · exact n10310_0_0j4
  · exact n10310_0_0j5
  · exact n10310_0_0j6
  · exact n10310_0_0j7
  · exact n10310_0_0j8
  · exact n10310_0_0j9
  · exact n10310_0_0j10
private theorem n10311_0_0j0 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t0
private theorem n10311_0_0j1 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t1
private theorem n10311_0_0j2 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t2
private theorem n10311_0_0j3 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t3
private theorem n10311_0_0j5 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t5
private theorem n10311_0_0j6 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10311_0_0v (fun _ => activeSpan137) n10311_0_0t6
private theorem n10311_0_0j7 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t7
private theorem n10311_0_0j8 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t8
private theorem n10311_0_0j9 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10311_0_0v (by simp) n10311_0_0t9
private theorem n10311_0_0j4 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10311_valid endpointValue10312_valid endpointPass10311_4
private theorem n10311_0_0j10 : SpanFeatureComponent (atomOwner ⟨10311,by decide⟩) 137 (⟨448931,655360,by decide,by decide⟩ : ℚ) (⟨484849097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10311_valid endpointValue10312_valid endpointPass10311_10
theorem atomReplay10311 : Numerics.SpanFeatureBounds (atomOwner ⟨10311,by decide⟩) (atomSpan ⟨10311,by decide⟩) (atomLeft ⟨10311,by decide⟩) (atomRight ⟨10311,by decide⟩) := by
  have hs : atomSpan ⟨10311,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10311,by decide⟩ = (⟨448931,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10311,by decide⟩ = (⟨484849097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10311_0_0j0
  · exact n10311_0_0j1
  · exact n10311_0_0j2
  · exact n10311_0_0j3
  · exact n10311_0_0j4
  · exact n10311_0_0j5
  · exact n10311_0_0j6
  · exact n10311_0_0j7
  · exact n10311_0_0j8
  · exact n10311_0_0j9
  · exact n10311_0_0j10
private theorem n10312_0_0j0 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t0
private theorem n10312_0_0j1 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t1
private theorem n10312_0_0j2 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t2
private theorem n10312_0_0j3 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t3
private theorem n10312_0_0j5 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t5
private theorem n10312_0_0j6 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10312_0_0v (fun _ => activeSpan137) n10312_0_0t6
private theorem n10312_0_0j7 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t7
private theorem n10312_0_0j8 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t8
private theorem n10312_0_0j9 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10312_0_0v (by simp) n10312_0_0t9
private theorem n10312_0_0j4 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10312_valid endpointValue10313_valid endpointPass10312_4
private theorem n10312_0_0j10 : SpanFeatureComponent (atomOwner ⟨10312,by decide⟩) 137 (⟨484849097,707788800,by decide,by decide⟩ : ℚ) (⟨946979,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10312_valid endpointValue10313_valid endpointPass10312_10
theorem atomReplay10312 : Numerics.SpanFeatureBounds (atomOwner ⟨10312,by decide⟩) (atomSpan ⟨10312,by decide⟩) (atomLeft ⟨10312,by decide⟩) (atomRight ⟨10312,by decide⟩) := by
  have hs : atomSpan ⟨10312,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10312,by decide⟩ = (⟨484849097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10312,by decide⟩ = (⟨946979,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10312_0_0j0
  · exact n10312_0_0j1
  · exact n10312_0_0j2
  · exact n10312_0_0j3
  · exact n10312_0_0j4
  · exact n10312_0_0j5
  · exact n10312_0_0j6
  · exact n10312_0_0j7
  · exact n10312_0_0j8
  · exact n10312_0_0j9
  · exact n10312_0_0j10
private theorem n10313_0_0j0 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t0
private theorem n10313_0_0j1 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t1
private theorem n10313_0_0j2 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t2
private theorem n10313_0_0j3 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t3
private theorem n10313_0_0j5 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t5
private theorem n10313_0_0j6 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10313_0_0v (fun _ => activeSpan137) n10313_0_0t6
private theorem n10313_0_0j7 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t7
private theorem n10313_0_0j8 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t8
private theorem n10313_0_0j9 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10313_0_0v (by simp) n10313_0_0t9
private theorem n10313_0_0j4 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10313_valid endpointValue10314_valid endpointPass10313_4
private theorem n10313_0_0j10 : SpanFeatureComponent (atomOwner ⟨10313,by decide⟩) 137 (⟨946979,1382400,by decide,by decide⟩ : ℚ) (⟨17957701,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10313_valid endpointValue10314_valid endpointPass10313_10
theorem atomReplay10313 : Numerics.SpanFeatureBounds (atomOwner ⟨10313,by decide⟩) (atomSpan ⟨10313,by decide⟩) (atomLeft ⟨10313,by decide⟩) (atomRight ⟨10313,by decide⟩) := by
  have hs : atomSpan ⟨10313,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10313,by decide⟩ = (⟨946979,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10313,by decide⟩ = (⟨17957701,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10313_0_0j0
  · exact n10313_0_0j1
  · exact n10313_0_0j2
  · exact n10313_0_0j3
  · exact n10313_0_0j4
  · exact n10313_0_0j5
  · exact n10313_0_0j6
  · exact n10313_0_0j7
  · exact n10313_0_0j8
  · exact n10313_0_0j9
  · exact n10313_0_0j10
private theorem n10314_0_0j0 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t0
private theorem n10314_0_0j1 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t1
private theorem n10314_0_0j2 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t2
private theorem n10314_0_0j3 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t3
private theorem n10314_0_0j5 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t5
private theorem n10314_0_0j6 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10314_0_0v (fun _ => activeSpan137) n10314_0_0t6
private theorem n10314_0_0j7 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t7
private theorem n10314_0_0j8 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t8
private theorem n10314_0_0j9 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10314_0_0v (by simp) n10314_0_0t9
private theorem n10314_0_0j4 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10314_valid endpointValue10315_valid endpointPass10314_4
private theorem n10314_0_0j10 : SpanFeatureComponent (atomOwner ⟨10314,by decide⟩) 137 (⟨17957701,26214400,by decide,by decide⟩ : ℚ) (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10314_valid endpointValue10315_valid endpointPass10314_10
theorem atomReplay10314 : Numerics.SpanFeatureBounds (atomOwner ⟨10314,by decide⟩) (atomSpan ⟨10314,by decide⟩) (atomLeft ⟨10314,by decide⟩) (atomRight ⟨10314,by decide⟩) := by
  have hs : atomSpan ⟨10314,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10314,by decide⟩ = (⟨17957701,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10314,by decide⟩ = (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10314_0_0j0
  · exact n10314_0_0j1
  · exact n10314_0_0j2
  · exact n10314_0_0j3
  · exact n10314_0_0j4
  · exact n10314_0_0j5
  · exact n10314_0_0j6
  · exact n10314_0_0j7
  · exact n10314_0_0j8
  · exact n10314_0_0j9
  · exact n10314_0_0j10
private theorem n10315_0_0j0 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t0
private theorem n10315_0_0j1 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t1
private theorem n10315_0_0j2 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t2
private theorem n10315_0_0j3 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t3
private theorem n10315_0_0j5 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t5
private theorem n10315_0_0j6 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10315_0_0v (fun _ => activeSpan137) n10315_0_0t6
private theorem n10315_0_0j7 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t7
private theorem n10315_0_0j8 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t8
private theorem n10315_0_0j9 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10315_0_0v (by simp) n10315_0_0t9
private theorem n10315_0_0j4 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10315_valid endpointValue10316_valid endpointPass10315_4
private theorem n10315_0_0j10 : SpanFeatureComponent (atomOwner ⟨10315,by decide⟩) 137 (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) (⟨60607891,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10315_valid endpointValue10316_valid endpointPass10315_10
theorem atomReplay10315 : Numerics.SpanFeatureBounds (atomOwner ⟨10315,by decide⟩) (atomSpan ⟨10315,by decide⟩) (atomLeft ⟨10315,by decide⟩) (atomRight ⟨10315,by decide⟩) := by
  have hs : atomSpan ⟨10315,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10315,by decide⟩ = (⟨3878883701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10315,by decide⟩ = (⟨60607891,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10315_0_0j0
  · exact n10315_0_0j1
  · exact n10315_0_0j2
  · exact n10315_0_0j3
  · exact n10315_0_0j4
  · exact n10315_0_0j5
  · exact n10315_0_0j6
  · exact n10315_0_0j7
  · exact n10315_0_0j8
  · exact n10315_0_0j9
  · exact n10315_0_0j10
private theorem n10316_0_0j0 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t0
private theorem n10316_0_0j1 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t1
private theorem n10316_0_0j2 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t2
private theorem n10316_0_0j3 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t3
private theorem n10316_0_0j5 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t5
private theorem n10316_0_0j6 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10316_0_0v (fun _ => activeSpan137) n10316_0_0t6
private theorem n10316_0_0j7 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t7
private theorem n10316_0_0j8 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t8
private theorem n10316_0_0j9 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10316_0_0v (by simp) n10316_0_0t9
private theorem n10316_0_0j4 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10316_valid endpointValue10317_valid endpointPass10316_4
private theorem n10316_0_0j10 : SpanFeatureComponent (atomOwner ⟨10316,by decide⟩) 137 (⟨60607891,88473600,by decide,by decide⟩ : ℚ) (⟨143663977,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10316_valid endpointValue10317_valid endpointPass10316_10
theorem atomReplay10316 : Numerics.SpanFeatureBounds (atomOwner ⟨10316,by decide⟩) (atomSpan ⟨10316,by decide⟩) (atomLeft ⟨10316,by decide⟩) (atomRight ⟨10316,by decide⟩) := by
  have hs : atomSpan ⟨10316,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10316,by decide⟩ = (⟨60607891,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10316,by decide⟩ = (⟨143663977,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10316_0_0j0
  · exact n10316_0_0j1
  · exact n10316_0_0j2
  · exact n10316_0_0j3
  · exact n10316_0_0j4
  · exact n10316_0_0j5
  · exact n10316_0_0j6
  · exact n10316_0_0j7
  · exact n10316_0_0j8
  · exact n10316_0_0j9
  · exact n10316_0_0j10
private theorem n10317_0_0j0 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t0
private theorem n10317_0_0j1 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t1
private theorem n10317_0_0j2 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t2
private theorem n10317_0_0j3 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t3
private theorem n10317_0_0j5 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t5
private theorem n10317_0_0j6 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10317_0_0v (fun _ => activeSpan137) n10317_0_0t6
private theorem n10317_0_0j7 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t7
private theorem n10317_0_0j8 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t8
private theorem n10317_0_0j9 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10317_0_0v (by simp) n10317_0_0t9
private theorem n10317_0_0j4 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10317_valid endpointValue10318_valid endpointPass10317_4
private theorem n10317_0_0j10 : SpanFeatureComponent (atomOwner ⟨10317,by decide⟩) 137 (⟨143663977,209715200,by decide,by decide⟩ : ℚ) (⟨96973769,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10317_valid endpointValue10318_valid endpointPass10317_10
theorem atomReplay10317 : Numerics.SpanFeatureBounds (atomOwner ⟨10317,by decide⟩) (atomSpan ⟨10317,by decide⟩) (atomLeft ⟨10317,by decide⟩) (atomRight ⟨10317,by decide⟩) := by
  have hs : atomSpan ⟨10317,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10317,by decide⟩ = (⟨143663977,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10317,by decide⟩ = (⟨96973769,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10317_0_0j0
  · exact n10317_0_0j1
  · exact n10317_0_0j2
  · exact n10317_0_0j3
  · exact n10317_0_0j4
  · exact n10317_0_0j5
  · exact n10317_0_0j6
  · exact n10317_0_0j7
  · exact n10317_0_0j8
  · exact n10317_0_0j9
  · exact n10317_0_0j10
private theorem n10318_0_0j0 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t0
private theorem n10318_0_0j1 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t1
private theorem n10318_0_0j2 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t2
private theorem n10318_0_0j3 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t3
private theorem n10318_0_0j5 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t5
private theorem n10318_0_0j6 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10318_0_0v (fun _ => activeSpan137) n10318_0_0t6
private theorem n10318_0_0j7 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t7
private theorem n10318_0_0j8 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t8
private theorem n10318_0_0j9 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10318_0_0v (by simp) n10318_0_0t9
private theorem n10318_0_0j4 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10318_valid endpointValue10319_valid endpointPass10318_4
private theorem n10318_0_0j10 : SpanFeatureComponent (atomOwner ⟨10318,by decide⟩) 137 (⟨96973769,141557760,by decide,by decide⟩ : ℚ) (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10318_valid endpointValue10319_valid endpointPass10318_10
theorem atomReplay10318 : Numerics.SpanFeatureBounds (atomOwner ⟨10318,by decide⟩) (atomSpan ⟨10318,by decide⟩) (atomLeft ⟨10318,by decide⟩) (atomRight ⟨10318,by decide⟩) := by
  have hs : atomSpan ⟨10318,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10318,by decide⟩ = (⟨96973769,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10318,by decide⟩ = (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10318_0_0j0
  · exact n10318_0_0j1
  · exact n10318_0_0j2
  · exact n10318_0_0j3
  · exact n10318_0_0j4
  · exact n10318_0_0j5
  · exact n10318_0_0j6
  · exact n10318_0_0j7
  · exact n10318_0_0j8
  · exact n10318_0_0j9
  · exact n10318_0_0j10
private theorem n10319_0_0j0 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t0
private theorem n10319_0_0j1 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t1
private theorem n10319_0_0j2 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t2
private theorem n10319_0_0j3 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t3
private theorem n10319_0_0j5 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t5
private theorem n10319_0_0j6 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10319_0_0v (fun _ => activeSpan137) n10319_0_0t6
private theorem n10319_0_0j7 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t7
private theorem n10319_0_0j8 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t8
private theorem n10319_0_0j9 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10319_0_0v (by simp) n10319_0_0t9
private theorem n10319_0_0j4 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10319_valid endpointValue10320_valid endpointPass10319_4
private theorem n10319_0_0j10 : SpanFeatureComponent (atomOwner ⟨10319,by decide⟩) 137 (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) (⟨280599,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10319_valid endpointValue10320_valid endpointPass10319_10
theorem atomReplay10319 : Numerics.SpanFeatureBounds (atomOwner ⟨10319,by decide⟩) (atomSpan ⟨10319,by decide⟩) (atomLeft ⟨10319,by decide⟩) (atomRight ⟨10319,by decide⟩) := by
  have hs : atomSpan ⟨10319,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10319,by decide⟩ = (⟨3878975161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10319,by decide⟩ = (⟨280599,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10319_0_0j0
  · exact n10319_0_0j1
  · exact n10319_0_0j2
  · exact n10319_0_0j3
  · exact n10319_0_0j4
  · exact n10319_0_0j5
  · exact n10319_0_0j6
  · exact n10319_0_0j7
  · exact n10319_0_0j8
  · exact n10319_0_0j9
  · exact n10319_0_0j10
private theorem n10320_0_0j0 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t0
private theorem n10320_0_0j1 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t1
private theorem n10320_0_0j2 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t2
private theorem n10320_0_0j3 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t3
private theorem n10320_0_0j5 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t5
private theorem n10320_0_0j6 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10320_0_0v (fun _ => activeSpan137) n10320_0_0t6
private theorem n10320_0_0j7 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t7
private theorem n10320_0_0j8 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t8
private theorem n10320_0_0j9 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10320_0_0v (by simp) n10320_0_0t9
private theorem n10320_0_0j4 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10320_valid endpointValue10321_valid endpointPass10320_4
private theorem n10320_0_0j10 : SpanFeatureComponent (atomOwner ⟨10320,by decide⟩) 137 (⟨280599,409600,by decide,by decide⟩ : ℚ) (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10320_valid endpointValue10321_valid endpointPass10320_10
theorem atomReplay10320 : Numerics.SpanFeatureBounds (atomOwner ⟨10320,by decide⟩) (atomSpan ⟨10320,by decide⟩) (atomLeft ⟨10320,by decide⟩) (atomRight ⟨10320,by decide⟩) := by
  have hs : atomSpan ⟨10320,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10320,by decide⟩ = (⟨280599,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10320,by decide⟩ = (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10320_0_0j0
  · exact n10320_0_0j1
  · exact n10320_0_0j2
  · exact n10320_0_0j3
  · exact n10320_0_0j4
  · exact n10320_0_0j5
  · exact n10320_0_0j6
  · exact n10320_0_0j7
  · exact n10320_0_0j8
  · exact n10320_0_0j9
  · exact n10320_0_0j10
private theorem n10321_0_0j0 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t0
private theorem n10321_0_0j1 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t1
private theorem n10321_0_0j2 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t2
private theorem n10321_0_0j3 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t3
private theorem n10321_0_0j5 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t5
private theorem n10321_0_0j6 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10321_0_0v (fun _ => activeSpan137) n10321_0_0t6
private theorem n10321_0_0j7 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t7
private theorem n10321_0_0j8 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t8
private theorem n10321_0_0j9 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10321_0_0v (by simp) n10321_0_0t9
private theorem n10321_0_0j4 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10321_valid endpointValue10322_valid endpointPass10321_4
private theorem n10321_0_0j10 : SpanFeatureComponent (atomOwner ⟨10321,by decide⟩) 137 (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) (⟨484881803,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10321_valid endpointValue10322_valid endpointPass10321_10
theorem atomReplay10321 : Numerics.SpanFeatureBounds (atomOwner ⟨10321,by decide⟩) (atomSpan ⟨10321,by decide⟩) (atomLeft ⟨10321,by decide⟩) (atomRight ⟨10321,by decide⟩) := by
  have hs : atomSpan ⟨10321,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10321,by decide⟩ = (⟨3879026999,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10321,by decide⟩ = (⟨484881803,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10321_0_0j0
  · exact n10321_0_0j1
  · exact n10321_0_0j2
  · exact n10321_0_0j3
  · exact n10321_0_0j4
  · exact n10321_0_0j5
  · exact n10321_0_0j6
  · exact n10321_0_0j7
  · exact n10321_0_0j8
  · exact n10321_0_0j9
  · exact n10321_0_0j10
private theorem n10322_0_0j0 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t0
private theorem n10322_0_0j1 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t1
private theorem n10322_0_0j2 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t2
private theorem n10322_0_0j3 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t3
private theorem n10322_0_0j5 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t5
private theorem n10322_0_0j6 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10322_0_0v (fun _ => activeSpan137) n10322_0_0t6
private theorem n10322_0_0j7 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t7
private theorem n10322_0_0j8 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t8
private theorem n10322_0_0j9 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10322_0_0v (by simp) n10322_0_0t9
private theorem n10322_0_0j4 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10322_valid endpointValue10323_valid endpointPass10322_4
private theorem n10322_0_0j10 : SpanFeatureComponent (atomOwner ⟨10322,by decide⟩) 137 (⟨484881803,707788800,by decide,by decide⟩ : ℚ) (⟨28733947,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10322_valid endpointValue10323_valid endpointPass10322_10
theorem atomReplay10322 : Numerics.SpanFeatureBounds (atomOwner ⟨10322,by decide⟩) (atomSpan ⟨10322,by decide⟩) (atomLeft ⟨10322,by decide⟩) (atomRight ⟨10322,by decide⟩) := by
  have hs : atomSpan ⟨10322,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10322,by decide⟩ = (⟨484881803,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10322,by decide⟩ = (⟨28733947,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10322_0_0j0
  · exact n10322_0_0j1
  · exact n10322_0_0j2
  · exact n10322_0_0j3
  · exact n10322_0_0j4
  · exact n10322_0_0j5
  · exact n10322_0_0j6
  · exact n10322_0_0j7
  · exact n10322_0_0j8
  · exact n10322_0_0j9
  · exact n10322_0_0j10
private theorem n10323_0_0j0 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t0
private theorem n10323_0_0j1 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t1
private theorem n10323_0_0j2 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t2
private theorem n10323_0_0j3 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t3
private theorem n10323_0_0j5 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t5
private theorem n10323_0_0j6 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10323_0_0v (fun _ => activeSpan137) n10323_0_0t6
private theorem n10323_0_0j7 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t7
private theorem n10323_0_0j8 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t8
private theorem n10323_0_0j9 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10323_0_0v (by simp) n10323_0_0t9
private theorem n10323_0_0j4 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10323_valid endpointValue10324_valid endpointPass10323_4
private theorem n10323_0_0j10 : SpanFeatureComponent (atomOwner ⟨10323,by decide⟩) 137 (⟨28733947,41943040,by decide,by decide⟩ : ℚ) (⟨60611129,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10323_valid endpointValue10324_valid endpointPass10323_10
theorem atomReplay10323 : Numerics.SpanFeatureBounds (atomOwner ⟨10323,by decide⟩) (atomSpan ⟨10323,by decide⟩) (atomLeft ⟨10323,by decide⟩) (atomRight ⟨10323,by decide⟩) := by
  have hs : atomSpan ⟨10323,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10323,by decide⟩ = (⟨28733947,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10323,by decide⟩ = (⟨60611129,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10323_0_0j0
  · exact n10323_0_0j1
  · exact n10323_0_0j2
  · exact n10323_0_0j3
  · exact n10323_0_0j4
  · exact n10323_0_0j5
  · exact n10323_0_0j6
  · exact n10323_0_0j7
  · exact n10323_0_0j8
  · exact n10323_0_0j9
  · exact n10323_0_0j10
private theorem n10324_0_0j0 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t0
private theorem n10324_0_0j1 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t1
private theorem n10324_0_0j2 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t2
private theorem n10324_0_0j3 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t3
private theorem n10324_0_0j5 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t5
private theorem n10324_0_0j6 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10324_0_0v (fun _ => activeSpan137) n10324_0_0t6
private theorem n10324_0_0j7 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t7
private theorem n10324_0_0j8 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t8
private theorem n10324_0_0j9 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10324_0_0v (by simp) n10324_0_0t9
private theorem n10324_0_0j4 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10324_valid endpointValue10325_valid endpointPass10324_4
private theorem n10324_0_0j10 : SpanFeatureComponent (atomOwner ⟨10324,by decide⟩) 137 (⟨60611129,88473600,by decide,by decide⟩ : ℚ) (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10324_valid endpointValue10325_valid endpointPass10324_10
theorem atomReplay10324 : Numerics.SpanFeatureBounds (atomOwner ⟨10324,by decide⟩) (atomSpan ⟨10324,by decide⟩) (atomLeft ⟨10324,by decide⟩) (atomRight ⟨10324,by decide⟩) := by
  have hs : atomSpan ⟨10324,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10324,by decide⟩ = (⟨60611129,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10324,by decide⟩ = (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10324_0_0j0
  · exact n10324_0_0j1
  · exact n10324_0_0j2
  · exact n10324_0_0j3
  · exact n10324_0_0j4
  · exact n10324_0_0j5
  · exact n10324_0_0j6
  · exact n10324_0_0j7
  · exact n10324_0_0j8
  · exact n10324_0_0j9
  · exact n10324_0_0j10
private theorem n10325_0_0j0 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t0
private theorem n10325_0_0j1 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t1
private theorem n10325_0_0j2 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t2
private theorem n10325_0_0j3 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t3
private theorem n10325_0_0j5 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t5
private theorem n10325_0_0j6 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10325_0_0v (fun _ => activeSpan137) n10325_0_0t6
private theorem n10325_0_0j7 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t7
private theorem n10325_0_0j8 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t8
private theorem n10325_0_0j9 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10325_0_0v (by simp) n10325_0_0t9
private theorem n10325_0_0j4 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10325_valid endpointValue10326_valid endpointPass10325_4
private theorem n10325_0_0j10 : SpanFeatureComponent (atomOwner ⟨10325,by decide⟩) 137 (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) (⟨17959139,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10325_valid endpointValue10326_valid endpointPass10325_10
theorem atomReplay10325 : Numerics.SpanFeatureBounds (atomOwner ⟨10325,by decide⟩) (atomSpan ⟨10325,by decide⟩) (atomLeft ⟨10325,by decide⟩) (atomRight ⟨10325,by decide⟩) := by
  have hs : atomSpan ⟨10325,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10325,by decide⟩ = (⟨3879142651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10325,by decide⟩ = (⟨17959139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10325_0_0j0
  · exact n10325_0_0j1
  · exact n10325_0_0j2
  · exact n10325_0_0j3
  · exact n10325_0_0j4
  · exact n10325_0_0j5
  · exact n10325_0_0j6
  · exact n10325_0_0j7
  · exact n10325_0_0j8
  · exact n10325_0_0j9
  · exact n10325_0_0j10
private theorem n10326_0_0j0 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t0
private theorem n10326_0_0j1 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t1
private theorem n10326_0_0j2 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t2
private theorem n10326_0_0j3 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t3
private theorem n10326_0_0j5 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t5
private theorem n10326_0_0j6 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10326_0_0v (fun _ => activeSpan137) n10326_0_0t6
private theorem n10326_0_0j7 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t7
private theorem n10326_0_0j8 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t8
private theorem n10326_0_0j9 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10326_0_0v (by simp) n10326_0_0t9
private theorem n10326_0_0j4 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10326_valid endpointValue10327_valid endpointPass10326_4
private theorem n10326_0_0j10 : SpanFeatureComponent (atomOwner ⟨10326,by decide⟩) 137 (⟨17959139,26214400,by decide,by decide⟩ : ℚ) (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10326_valid endpointValue10327_valid endpointPass10326_10
theorem atomReplay10326 : Numerics.SpanFeatureBounds (atomOwner ⟨10326,by decide⟩) (atomSpan ⟨10326,by decide⟩) (atomLeft ⟨10326,by decide⟩) (atomRight ⟨10326,by decide⟩) := by
  have hs : atomSpan ⟨10326,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10326,by decide⟩ = (⟨17959139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10326,by decide⟩ = (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10326_0_0j0
  · exact n10326_0_0j1
  · exact n10326_0_0j2
  · exact n10326_0_0j3
  · exact n10326_0_0j4
  · exact n10326_0_0j5
  · exact n10326_0_0j6
  · exact n10326_0_0j7
  · exact n10326_0_0j8
  · exact n10326_0_0j9
  · exact n10326_0_0j10
private theorem n10327_0_0j0 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t0
private theorem n10327_0_0j1 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t1
private theorem n10327_0_0j2 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t2
private theorem n10327_0_0j3 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t3
private theorem n10327_0_0j5 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t5
private theorem n10327_0_0j6 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10327_0_0v (fun _ => activeSpan137) n10327_0_0t6
private theorem n10327_0_0j7 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t7
private theorem n10327_0_0j8 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t8
private theorem n10327_0_0j9 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10327_0_0v (by simp) n10327_0_0t9
private theorem n10327_0_0j4 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10327_valid endpointValue10328_valid endpointPass10327_4
private theorem n10327_0_0j10 : SpanFeatureComponent (atomOwner ⟨10327,by decide⟩) 137 (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) (⟨23677,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10327_valid endpointValue10328_valid endpointPass10327_10
theorem atomReplay10327 : Numerics.SpanFeatureBounds (atomOwner ⟨10327,by decide⟩) (atomSpan ⟨10327,by decide⟩) (atomLeft ⟨10327,by decide⟩) (atomRight ⟨10327,by decide⟩) := by
  have hs : atomSpan ⟨10327,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10327,by decide⟩ = (⟨3879206369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10327,by decide⟩ = (⟨23677,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10327_0_0j0
  · exact n10327_0_0j1
  · exact n10327_0_0j2
  · exact n10327_0_0j3
  · exact n10327_0_0j4
  · exact n10327_0_0j5
  · exact n10327_0_0j6
  · exact n10327_0_0j7
  · exact n10327_0_0j8
  · exact n10327_0_0j9
  · exact n10327_0_0j10
private theorem n10328_0_0j0 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t0
private theorem n10328_0_0j1 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t1
private theorem n10328_0_0j2 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t2
private theorem n10328_0_0j3 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t3
private theorem n10328_0_0j5 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t5
private theorem n10328_0_0j6 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10328_0_0v (fun _ => activeSpan137) n10328_0_0t6
private theorem n10328_0_0j7 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t7
private theorem n10328_0_0j8 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t8
private theorem n10328_0_0j9 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10328_0_0v (by simp) n10328_0_0t9
private theorem n10328_0_0j4 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10328_valid endpointValue10329_valid endpointPass10328_4
private theorem n10328_0_0j10 : SpanFeatureComponent (atomOwner ⟨10328,by decide⟩) 137 (⟨23677,34560,by decide,by decide⟩ : ℚ) (⟨143676813,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10328_valid endpointValue10329_valid endpointPass10328_10
theorem atomReplay10328 : Numerics.SpanFeatureBounds (atomOwner ⟨10328,by decide⟩) (atomSpan ⟨10328,by decide⟩) (atomLeft ⟨10328,by decide⟩) (atomRight ⟨10328,by decide⟩) := by
  have hs : atomSpan ⟨10328,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10328,by decide⟩ = (⟨23677,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10328,by decide⟩ = (⟨143676813,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10328_0_0j0
  · exact n10328_0_0j1
  · exact n10328_0_0j2
  · exact n10328_0_0j3
  · exact n10328_0_0j4
  · exact n10328_0_0j5
  · exact n10328_0_0j6
  · exact n10328_0_0j7
  · exact n10328_0_0j8
  · exact n10328_0_0j9
  · exact n10328_0_0j10
private theorem n10329_0_0j0 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t0
private theorem n10329_0_0j1 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t1
private theorem n10329_0_0j2 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t2
private theorem n10329_0_0j3 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t3
private theorem n10329_0_0j5 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t5
private theorem n10329_0_0j6 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10329_0_0v (fun _ => activeSpan137) n10329_0_0t6
private theorem n10329_0_0j7 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t7
private theorem n10329_0_0j8 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t8
private theorem n10329_0_0j9 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10329_0_0v (by simp) n10329_0_0t9
private theorem n10329_0_0j4 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10329_valid endpointValue10330_valid endpointPass10329_4
private theorem n10329_0_0j10 : SpanFeatureComponent (atomOwner ⟨10329,by decide⟩) 137 (⟨143676813,209715200,by decide,by decide⟩ : ℚ) (⟨484913647,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10329_valid endpointValue10330_valid endpointPass10329_10
theorem atomReplay10329 : Numerics.SpanFeatureBounds (atomOwner ⟨10329,by decide⟩) (atomSpan ⟨10329,by decide⟩) (atomLeft ⟨10329,by decide⟩) (atomRight ⟨10329,by decide⟩) := by
  have hs : atomSpan ⟨10329,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10329,by decide⟩ = (⟨143676813,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10329,by decide⟩ = (⟨484913647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10329_0_0j0
  · exact n10329_0_0j1
  · exact n10329_0_0j2
  · exact n10329_0_0j3
  · exact n10329_0_0j4
  · exact n10329_0_0j5
  · exact n10329_0_0j6
  · exact n10329_0_0j7
  · exact n10329_0_0j8
  · exact n10329_0_0j9
  · exact n10329_0_0j10
private theorem n10330_0_0j0 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t0
private theorem n10330_0_0j1 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t1
private theorem n10330_0_0j2 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t2
private theorem n10330_0_0j3 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t3
private theorem n10330_0_0j5 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t5
private theorem n10330_0_0j6 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10330_0_0v (fun _ => activeSpan137) n10330_0_0t6
private theorem n10330_0_0j7 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t7
private theorem n10330_0_0j8 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t8
private theorem n10330_0_0j9 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10330_0_0v (by simp) n10330_0_0t9
private theorem n10330_0_0j4 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10330_valid endpointValue10331_valid endpointPass10330_4
private theorem n10330_0_0j10 : SpanFeatureComponent (atomOwner ⟨10330,by decide⟩) 137 (⟨484913647,707788800,by decide,by decide⟩ : ℚ) (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10330_valid endpointValue10331_valid endpointPass10330_10
theorem atomReplay10330 : Numerics.SpanFeatureBounds (atomOwner ⟨10330,by decide⟩) (atomSpan ⟨10330,by decide⟩) (atomLeft ⟨10330,by decide⟩) (atomRight ⟨10330,by decide⟩) := by
  have hs : atomSpan ⟨10330,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10330,by decide⟩ = (⟨484913647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10330,by decide⟩ = (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10330_0_0j0
  · exact n10330_0_0j1
  · exact n10330_0_0j2
  · exact n10330_0_0j3
  · exact n10330_0_0j4
  · exact n10330_0_0j5
  · exact n10330_0_0j6
  · exact n10330_0_0j7
  · exact n10330_0_0j8
  · exact n10330_0_0j9
  · exact n10330_0_0j10
private theorem n10331_0_0j0 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t0
private theorem n10331_0_0j1 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t1
private theorem n10331_0_0j2 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t2
private theorem n10331_0_0j3 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t3
private theorem n10331_0_0j5 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t5
private theorem n10331_0_0j6 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10331_0_0v (fun _ => activeSpan137) n10331_0_0t6
private theorem n10331_0_0j7 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t7
private theorem n10331_0_0j8 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t8
private theorem n10331_0_0j9 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10331_0_0v (by simp) n10331_0_0t9
private theorem n10331_0_0j4 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10331_valid endpointValue10332_valid endpointPass10331_4
private theorem n10331_0_0j10 : SpanFeatureComponent (atomOwner ⟨10331,by decide⟩) 137 (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) (⟨2245013,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10331_valid endpointValue10332_valid endpointPass10331_10
theorem atomReplay10331 : Numerics.SpanFeatureBounds (atomOwner ⟨10331,by decide⟩) (atomSpan ⟨10331,by decide⟩) (atomLeft ⟨10331,by decide⟩) (atomRight ⟨10331,by decide⟩) := by
  have hs : atomSpan ⟨10331,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10331,by decide⟩ = (⟨3879345349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10331,by decide⟩ = (⟨2245013,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10331_0_0j0
  · exact n10331_0_0j1
  · exact n10331_0_0j2
  · exact n10331_0_0j3
  · exact n10331_0_0j4
  · exact n10331_0_0j5
  · exact n10331_0_0j6
  · exact n10331_0_0j7
  · exact n10331_0_0j8
  · exact n10331_0_0j9
  · exact n10331_0_0j10
private theorem n10332_0_0j0 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t0
private theorem n10332_0_0j1 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t1
private theorem n10332_0_0j2 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t2
private theorem n10332_0_0j3 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t3
private theorem n10332_0_0j5 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t5
private theorem n10332_0_0j6 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10332_0_0v (fun _ => activeSpan137) n10332_0_0t6
private theorem n10332_0_0j7 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t7
private theorem n10332_0_0j8 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t8
private theorem n10332_0_0j9 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10332_0_0v (by simp) n10332_0_0t9
private theorem n10332_0_0j4 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10332_valid endpointValue10333_valid endpointPass10332_4
private theorem n10332_0_0j10 : SpanFeatureComponent (atomOwner ⟨10332,by decide⟩) 137 (⟨2245013,3276800,by decide,by decide⟩ : ℚ) (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10332_valid endpointValue10333_valid endpointPass10332_10
theorem atomReplay10332 : Numerics.SpanFeatureBounds (atomOwner ⟨10332,by decide⟩) (atomSpan ⟨10332,by decide⟩) (atomLeft ⟨10332,by decide⟩) (atomRight ⟨10332,by decide⟩) := by
  have hs : atomSpan ⟨10332,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10332,by decide⟩ = (⟨2245013,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10332,by decide⟩ = (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10332_0_0j0
  · exact n10332_0_0j1
  · exact n10332_0_0j2
  · exact n10332_0_0j3
  · exact n10332_0_0j4
  · exact n10332_0_0j5
  · exact n10332_0_0j6
  · exact n10332_0_0j7
  · exact n10332_0_0j8
  · exact n10332_0_0j9
  · exact n10332_0_0j10
private theorem n10333_0_0j0 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t0
private theorem n10333_0_0j1 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t1
private theorem n10333_0_0j2 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t2
private theorem n10333_0_0j3 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t3
private theorem n10333_0_0j5 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t5
private theorem n10333_0_0j6 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10333_0_0v (fun _ => activeSpan137) n10333_0_0t6
private theorem n10333_0_0j7 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t7
private theorem n10333_0_0j8 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t8
private theorem n10333_0_0j9 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10333_0_0v (by simp) n10333_0_0t9
private theorem n10333_0_0j4 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10333_valid endpointValue10334_valid endpointPass10333_4
private theorem n10333_0_0j10 : SpanFeatureComponent (atomOwner ⟨10333,by decide⟩) 137 (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10333_valid endpointValue10334_valid endpointPass10333_10
theorem atomReplay10333 : Numerics.SpanFeatureBounds (atomOwner ⟨10333,by decide⟩) (atomSpan ⟨10333,by decide⟩) (atomLeft ⟨10333,by decide⟩) (atomRight ⟨10333,by decide⟩) := by
  have hs : atomSpan ⟨10333,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10333,by decide⟩ = (⟨31035210983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10333,by decide⟩ = (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10333_0_0j0
  · exact n10333_0_0j1
  · exact n10333_0_0j2
  · exact n10333_0_0j3
  · exact n10333_0_0j4
  · exact n10333_0_0j5
  · exact n10333_0_0j6
  · exact n10333_0_0j7
  · exact n10333_0_0j8
  · exact n10333_0_0j9
  · exact n10333_0_0j10
private theorem n10334_0_0j0 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t0
private theorem n10334_0_0j1 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t1
private theorem n10334_0_0j2 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t2
private theorem n10334_0_0j3 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t3
private theorem n10334_0_0j5 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t5
private theorem n10334_0_0j6 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10334_0_0v (fun _ => activeSpan137) n10334_0_0t6
private theorem n10334_0_0j7 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t7
private theorem n10334_0_0j8 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t8
private theorem n10334_0_0j9 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10334_0_0v (by simp) n10334_0_0t9
private theorem n10334_0_0j4 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10334_valid endpointValue10335_valid endpointPass10334_4
private theorem n10334_0_0j10 : SpanFeatureComponent (atomOwner ⟨10334,by decide⟩) 137 (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10334_valid endpointValue10335_valid endpointPass10334_10
theorem atomReplay10334 : Numerics.SpanFeatureBounds (atomOwner ⟨10334,by decide⟩) (atomSpan ⟨10334,by decide⟩) (atomLeft ⟨10334,by decide⟩) (atomRight ⟨10334,by decide⟩) := by
  have hs : atomSpan ⟨10334,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10334,by decide⟩ = (⟨775884103,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10334,by decide⟩ = (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10334_0_0j0
  · exact n10334_0_0j1
  · exact n10334_0_0j2
  · exact n10334_0_0j3
  · exact n10334_0_0j4
  · exact n10334_0_0j5
  · exact n10334_0_0j6
  · exact n10334_0_0j7
  · exact n10334_0_0j8
  · exact n10334_0_0j9
  · exact n10334_0_0j10
private theorem n10335_0_0j0 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t0
private theorem n10335_0_0j1 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t1
private theorem n10335_0_0j2 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t2
private theorem n10335_0_0j3 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t3
private theorem n10335_0_0j5 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t5
private theorem n10335_0_0j6 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10335_0_0v (fun _ => activeSpan137) n10335_0_0t6
private theorem n10335_0_0j7 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t7
private theorem n10335_0_0j8 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t8
private theorem n10335_0_0j9 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10335_0_0v (by simp) n10335_0_0t9
private theorem n10335_0_0j4 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10335_valid endpointValue10336_valid endpointPass10335_4
private theorem n10335_0_0j10 : SpanFeatureComponent (atomOwner ⟨10335,by decide⟩) 137 (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) (⟨484932437,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10335_valid endpointValue10336_valid endpointPass10335_10
theorem atomReplay10335 : Numerics.SpanFeatureBounds (atomOwner ⟨10335,by decide⟩) (atomSpan ⟨10335,by decide⟩) (atomLeft ⟨10335,by decide⟩) (atomRight ⟨10335,by decide⟩) := by
  have hs : atomSpan ⟨10335,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10335,by decide⟩ = (⟨1149463671,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10335,by decide⟩ = (⟨484932437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10335_0_0j0
  · exact n10335_0_0j1
  · exact n10335_0_0j2
  · exact n10335_0_0j3
  · exact n10335_0_0j4
  · exact n10335_0_0j5
  · exact n10335_0_0j6
  · exact n10335_0_0j7
  · exact n10335_0_0j8
  · exact n10335_0_0j9
  · exact n10335_0_0j10

theorem replayPart322 : CoversIndices AtomReplayed 10304 10336 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10304 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10304
  · intro h
    exact atomReplay10305
  · intro h
    exact atomReplay10306
  · intro h
    exact atomReplay10307
  · intro h
    exact atomReplay10308
  · intro h
    exact atomReplay10309
  · intro h
    exact atomReplay10310
  · intro h
    exact atomReplay10311
  · intro h
    exact atomReplay10312
  · intro h
    exact atomReplay10313
  · intro h
    exact atomReplay10314
  · intro h
    exact atomReplay10315
  · intro h
    exact atomReplay10316
  · intro h
    exact atomReplay10317
  · intro h
    exact atomReplay10318
  · intro h
    exact atomReplay10319
  · intro h
    exact atomReplay10320
  · intro h
    exact atomReplay10321
  · intro h
    exact atomReplay10322
  · intro h
    exact atomReplay10323
  · intro h
    exact atomReplay10324
  · intro h
    exact atomReplay10325
  · intro h
    exact atomReplay10326
  · intro h
    exact atomReplay10327
  · intro h
    exact atomReplay10328
  · intro h
    exact atomReplay10329
  · intro h
    exact atomReplay10330
  · intro h
    exact atomReplay10331
  · intro h
    exact atomReplay10332
  · intro h
    exact atomReplay10333
  · intro h
    exact atomReplay10334
  · intro h
    exact atomReplay10335
end Frankl.CertificateFeature
