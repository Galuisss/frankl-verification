import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part285
import Frankl.CertificateFeatureReplay.Part283
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9120_0_0j0 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t0
private theorem n9120_0_0j1 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t1
private theorem n9120_0_0j2 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t2
private theorem n9120_0_0j3 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t3
private theorem n9120_0_0j5 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t5
private theorem n9120_0_0j6 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9120_0_0v (fun _ => activeSpan134) n9120_0_0t6
private theorem n9120_0_0j7 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t7
private theorem n9120_0_0j8 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t8
private theorem n9120_0_0j9 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9120_0_0v (by simp) n9120_0_0t9
private theorem n9120_0_0j4 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9120_valid endpointValue9121_valid endpointPass9120_4
private theorem n9120_0_0j10 : SpanFeatureComponent (atomOwner ⟨9120,by decide⟩) 134 (⟨477413821,707788800,by decide,by decide⟩ : ℚ) (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9120_valid endpointValue9121_valid endpointPass9120_10
theorem atomReplay9120 : Numerics.SpanFeatureBounds (atomOwner ⟨9120,by decide⟩) (atomSpan ⟨9120,by decide⟩) (atomLeft ⟨9120,by decide⟩) (atomRight ⟨9120,by decide⟩) := by
  have hs : atomSpan ⟨9120,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9120,by decide⟩ = (⟨477413821,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9120,by decide⟩ = (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9120_0_0j0
  · exact n9120_0_0j1
  · exact n9120_0_0j2
  · exact n9120_0_0j3
  · exact n9120_0_0j4
  · exact n9120_0_0j5
  · exact n9120_0_0j6
  · exact n9120_0_0j7
  · exact n9120_0_0j8
  · exact n9120_0_0j9
  · exact n9120_0_0j10
private theorem n9121_0_0j0 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t0
private theorem n9121_0_0j1 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t1
private theorem n9121_0_0j2 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t2
private theorem n9121_0_0j3 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t3
private theorem n9121_0_0j5 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t5
private theorem n9121_0_0j6 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9121_0_0v (fun _ => activeSpan134) n9121_0_0t6
private theorem n9121_0_0j7 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t7
private theorem n9121_0_0j8 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t8
private theorem n9121_0_0j9 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9121_0_0v (by simp) n9121_0_0t9
private theorem n9121_0_0j4 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9121_valid endpointValue9122_valid endpointPass9121_4
private theorem n9121_0_0j10 : SpanFeatureComponent (atomOwner ⟨9121,by decide⟩) 134 (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) (⟨276291,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9121_valid endpointValue9122_valid endpointPass9121_10
theorem atomReplay9121 : Numerics.SpanFeatureBounds (atomOwner ⟨9121,by decide⟩) (atomSpan ⟨9121,by decide⟩) (atomLeft ⟨9121,by decide⟩) (atomRight ⟨9121,by decide⟩) := by
  have hs : atomSpan ⟨9121,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9121,by decide⟩ = (⟨3819379033,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9121,by decide⟩ = (⟨276291,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9121_0_0j0
  · exact n9121_0_0j1
  · exact n9121_0_0j2
  · exact n9121_0_0j3
  · exact n9121_0_0j4
  · exact n9121_0_0j5
  · exact n9121_0_0j6
  · exact n9121_0_0j7
  · exact n9121_0_0j8
  · exact n9121_0_0j9
  · exact n9121_0_0j10
private theorem n9122_0_0j0 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t0
private theorem n9122_0_0j1 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t1
private theorem n9122_0_0j2 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t2
private theorem n9122_0_0j3 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t3
private theorem n9122_0_0j5 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t5
private theorem n9122_0_0j6 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9122_0_0v (fun _ => activeSpan134) n9122_0_0t6
private theorem n9122_0_0j7 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t7
private theorem n9122_0_0j8 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t8
private theorem n9122_0_0j9 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9122_0_0v (by simp) n9122_0_0t9
private theorem n9122_0_0j4 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9122_valid endpointValue9123_valid endpointPass9122_4
private theorem n9122_0_0j10 : SpanFeatureComponent (atomOwner ⟨9122,by decide⟩) 134 (⟨276291,409600,by decide,by decide⟩ : ℚ) (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9122_valid endpointValue9123_valid endpointPass9122_10
theorem atomReplay9122 : Numerics.SpanFeatureBounds (atomOwner ⟨9122,by decide⟩) (atomSpan ⟨9122,by decide⟩) (atomLeft ⟨9122,by decide⟩) (atomRight ⟨9122,by decide⟩) := by
  have hs : atomSpan ⟨9122,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9122,by decide⟩ = (⟨276291,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9122,by decide⟩ = (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9122_0_0j0
  · exact n9122_0_0j1
  · exact n9122_0_0j2
  · exact n9122_0_0j3
  · exact n9122_0_0j4
  · exact n9122_0_0j5
  · exact n9122_0_0j6
  · exact n9122_0_0j7
  · exact n9122_0_0j8
  · exact n9122_0_0j9
  · exact n9122_0_0j10
private theorem n9123_0_0j0 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t0
private theorem n9123_0_0j1 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t1
private theorem n9123_0_0j2 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t2
private theorem n9123_0_0j3 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t3
private theorem n9123_0_0j5 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t5
private theorem n9123_0_0j6 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9123_0_0v (fun _ => activeSpan134) n9123_0_0t6
private theorem n9123_0_0j7 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t7
private theorem n9123_0_0j8 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t8
private theorem n9123_0_0j9 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9123_0_0v (by simp) n9123_0_0t9
private theorem n9123_0_0j4 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9123_valid endpointValue9124_valid endpointPass9123_4
private theorem n9123_0_0j10 : SpanFeatureComponent (atomOwner ⟨9123,by decide⟩) 134 (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) (⟨95489503,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9123_valid endpointValue9124_valid endpointPass9123_10
theorem atomReplay9123 : Numerics.SpanFeatureBounds (atomOwner ⟨9123,by decide⟩) (atomSpan ⟨9123,by decide⟩) (atomLeft ⟨9123,by decide⟩) (atomRight ⟨9123,by decide⟩) := by
  have hs : atomSpan ⟨9123,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9123,by decide⟩ = (⟨763902763,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9123,by decide⟩ = (⟨95489503,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9123_0_0j0
  · exact n9123_0_0j1
  · exact n9123_0_0j2
  · exact n9123_0_0j3
  · exact n9123_0_0j4
  · exact n9123_0_0j5
  · exact n9123_0_0j6
  · exact n9123_0_0j7
  · exact n9123_0_0j8
  · exact n9123_0_0j9
  · exact n9123_0_0j10
private theorem n9124_0_0j0 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t0
private theorem n9124_0_0j1 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t1
private theorem n9124_0_0j2 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t2
private theorem n9124_0_0j3 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t3
private theorem n9124_0_0j5 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t5
private theorem n9124_0_0j6 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9124_0_0v (fun _ => activeSpan134) n9124_0_0t6
private theorem n9124_0_0j7 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t7
private theorem n9124_0_0j8 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t8
private theorem n9124_0_0j9 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9124_0_0v (by simp) n9124_0_0t9
private theorem n9124_0_0j4 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9124_valid endpointValue9125_valid endpointPass9124_4
private theorem n9124_0_0j10 : SpanFeatureComponent (atomOwner ⟨9124,by decide⟩) 134 (⟨95489503,141557760,by decide,by decide⟩ : ℚ) (⟨141468359,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9124_valid endpointValue9125_valid endpointPass9124_10
theorem atomReplay9124 : Numerics.SpanFeatureBounds (atomOwner ⟨9124,by decide⟩) (atomSpan ⟨9124,by decide⟩) (atomLeft ⟨9124,by decide⟩) (atomRight ⟨9124,by decide⟩) := by
  have hs : atomSpan ⟨9124,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9124,by decide⟩ = (⟨95489503,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9124,by decide⟩ = (⟨141468359,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9124_0_0j0
  · exact n9124_0_0j1
  · exact n9124_0_0j2
  · exact n9124_0_0j3
  · exact n9124_0_0j4
  · exact n9124_0_0j5
  · exact n9124_0_0j6
  · exact n9124_0_0j7
  · exact n9124_0_0j8
  · exact n9124_0_0j9
  · exact n9124_0_0j10
private theorem n9125_0_0j0 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t0
private theorem n9125_0_0j1 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t1
private theorem n9125_0_0j2 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t2
private theorem n9125_0_0j3 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t3
private theorem n9125_0_0j5 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t5
private theorem n9125_0_0j6 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9125_0_0v (fun _ => activeSpan134) n9125_0_0t6
private theorem n9125_0_0j7 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t7
private theorem n9125_0_0j8 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t8
private theorem n9125_0_0j9 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9125_0_0v (by simp) n9125_0_0t9
private theorem n9125_0_0j4 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9125_valid endpointValue9126_valid endpointPass9125_4
private theorem n9125_0_0j10 : SpanFeatureComponent (atomOwner ⟨9125,by decide⟩) 134 (⟨141468359,209715200,by decide,by decide⟩ : ℚ) (⟨59682977,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9125_valid endpointValue9126_valid endpointPass9125_10
theorem atomReplay9125 : Numerics.SpanFeatureBounds (atomOwner ⟨9125,by decide⟩) (atomSpan ⟨9125,by decide⟩) (atomLeft ⟨9125,by decide⟩) (atomRight ⟨9125,by decide⟩) := by
  have hs : atomSpan ⟨9125,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9125,by decide⟩ = (⟨141468359,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9125,by decide⟩ = (⟨59682977,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9125_0_0j0
  · exact n9125_0_0j1
  · exact n9125_0_0j2
  · exact n9125_0_0j3
  · exact n9125_0_0j4
  · exact n9125_0_0j5
  · exact n9125_0_0j6
  · exact n9125_0_0j7
  · exact n9125_0_0j8
  · exact n9125_0_0j9
  · exact n9125_0_0j10
private theorem n9126_0_0j0 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t0
private theorem n9126_0_0j1 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t1
private theorem n9126_0_0j2 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t2
private theorem n9126_0_0j3 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t3
private theorem n9126_0_0j5 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t5
private theorem n9126_0_0j6 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9126_0_0v (fun _ => activeSpan134) n9126_0_0t6
private theorem n9126_0_0j7 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t7
private theorem n9126_0_0j8 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t8
private theorem n9126_0_0j9 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9126_0_0v (by simp) n9126_0_0t9
private theorem n9126_0_0j4 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9126_valid endpointValue9127_valid endpointPass9126_4
private theorem n9126_0_0j10 : SpanFeatureComponent (atomOwner ⟨9126,by decide⟩) 134 (⟨59682977,88473600,by decide,by decide⟩ : ℚ) (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9126_valid endpointValue9127_valid endpointPass9126_10
theorem atomReplay9126 : Numerics.SpanFeatureBounds (atomOwner ⟨9126,by decide⟩) (atomSpan ⟨9126,by decide⟩) (atomLeft ⟨9126,by decide⟩) (atomRight ⟨9126,by decide⟩) := by
  have hs : atomSpan ⟨9126,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9126,by decide⟩ = (⟨59682977,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9126,by decide⟩ = (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9126_0_0j0
  · exact n9126_0_0j1
  · exact n9126_0_0j2
  · exact n9126_0_0j3
  · exact n9126_0_0j4
  · exact n9126_0_0j5
  · exact n9126_0_0j6
  · exact n9126_0_0j7
  · exact n9126_0_0j8
  · exact n9126_0_0j9
  · exact n9126_0_0j10
private theorem n9127_0_0j0 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t0
private theorem n9127_0_0j1 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t1
private theorem n9127_0_0j2 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t2
private theorem n9127_0_0j3 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t3
private theorem n9127_0_0j5 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t5
private theorem n9127_0_0j6 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9127_0_0v (fun _ => activeSpan134) n9127_0_0t6
private theorem n9127_0_0j7 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t7
private theorem n9127_0_0j8 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t8
private theorem n9127_0_0j9 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9127_0_0v (by simp) n9127_0_0t9
private theorem n9127_0_0j4 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9127_valid endpointValue9128_valid endpointPass9127_4
private theorem n9127_0_0j10 : SpanFeatureComponent (atomOwner ⟨9127,by decide⟩) 134 (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) (⟨3536887,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9127_valid endpointValue9128_valid endpointPass9127_10
theorem atomReplay9127 : Numerics.SpanFeatureBounds (atomOwner ⟨9127,by decide⟩) (atomSpan ⟨9127,by decide⟩) (atomLeft ⟨9127,by decide⟩) (atomRight ⟨9127,by decide⟩) := by
  have hs : atomSpan ⟨9127,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9127,by decide⟩ = (⟨3819774619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9127,by decide⟩ = (⟨3536887,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9127_0_0j0
  · exact n9127_0_0j1
  · exact n9127_0_0j2
  · exact n9127_0_0j3
  · exact n9127_0_0j4
  · exact n9127_0_0j5
  · exact n9127_0_0j6
  · exact n9127_0_0j7
  · exact n9127_0_0j8
  · exact n9127_0_0j9
  · exact n9127_0_0j10
private theorem n9128_0_0j0 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t0
private theorem n9128_0_0j1 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t1
private theorem n9128_0_0j2 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t2
private theorem n9128_0_0j3 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t3
private theorem n9128_0_0j5 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t5
private theorem n9128_0_0j6 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9128_0_0v (fun _ => activeSpan134) n9128_0_0t6
private theorem n9128_0_0j7 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t7
private theorem n9128_0_0j8 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t8
private theorem n9128_0_0j9 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9128_0_0v (by simp) n9128_0_0t9
private theorem n9128_0_0j4 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9128_valid endpointValue9129_valid endpointPass9128_4
private theorem n9128_0_0j10 : SpanFeatureComponent (atomOwner ⟨9128,by decide⟩) 134 (⟨3536887,5242880,by decide,by decide⟩ : ℚ) (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9128_valid endpointValue9129_valid endpointPass9128_10
theorem atomReplay9128 : Numerics.SpanFeatureBounds (atomOwner ⟨9128,by decide⟩) (atomSpan ⟨9128,by decide⟩) (atomLeft ⟨9128,by decide⟩) (atomRight ⟨9128,by decide⟩) := by
  have hs : atomSpan ⟨9128,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9128,by decide⟩ = (⟨3536887,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9128,by decide⟩ = (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9128_0_0j0
  · exact n9128_0_0j1
  · exact n9128_0_0j2
  · exact n9128_0_0j3
  · exact n9128_0_0j4
  · exact n9128_0_0j5
  · exact n9128_0_0j6
  · exact n9128_0_0j7
  · exact n9128_0_0j8
  · exact n9128_0_0j9
  · exact n9128_0_0j10
private theorem n9129_0_0j0 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t0
private theorem n9129_0_0j1 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t1
private theorem n9129_0_0j2 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t2
private theorem n9129_0_0j3 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t3
private theorem n9129_0_0j5 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t5
private theorem n9129_0_0j6 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9129_0_0v (fun _ => activeSpan134) n9129_0_0t6
private theorem n9129_0_0j7 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t7
private theorem n9129_0_0j8 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t8
private theorem n9129_0_0j9 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9129_0_0v (by simp) n9129_0_0t9
private theorem n9129_0_0j4 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9129_valid endpointValue9130_valid endpointPass9129_4
private theorem n9129_0_0j10 : SpanFeatureComponent (atomOwner ⟨9129,by decide⟩) 134 (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) (⟨3643,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9129_valid endpointValue9130_valid endpointPass9129_10
theorem atomReplay9129 : Numerics.SpanFeatureBounds (atomOwner ⟨9129,by decide⟩) (atomSpan ⟨9129,by decide⟩) (atomLeft ⟨9129,by decide⟩) (atomRight ⟨9129,by decide⟩) := by
  have hs : atomSpan ⟨9129,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9129,by decide⟩ = (⟨763980109,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9129,by decide⟩ = (⟨3643,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9129_0_0j0
  · exact n9129_0_0j1
  · exact n9129_0_0j2
  · exact n9129_0_0j3
  · exact n9129_0_0j4
  · exact n9129_0_0j5
  · exact n9129_0_0j6
  · exact n9129_0_0j7
  · exact n9129_0_0j8
  · exact n9129_0_0j9
  · exact n9129_0_0j10
private theorem n9130_0_0j0 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t0
private theorem n9130_0_0j1 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t1
private theorem n9130_0_0j2 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t2
private theorem n9130_0_0j3 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t3
private theorem n9130_0_0j5 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t5
private theorem n9130_0_0j6 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9130_0_0v (fun _ => activeSpan134) n9130_0_0t6
private theorem n9130_0_0j7 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t7
private theorem n9130_0_0j8 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t8
private theorem n9130_0_0j9 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9130_0_0v (by simp) n9130_0_0t9
private theorem n9130_0_0j4 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9130_valid endpointValue9131_valid endpointPass9130_4
private theorem n9130_0_0j10 : SpanFeatureComponent (atomOwner ⟨9130,by decide⟩) 134 (⟨3643,5400,by decide,by decide⟩ : ℚ) (⟨141482349,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9130_valid endpointValue9131_valid endpointPass9130_10
theorem atomReplay9130 : Numerics.SpanFeatureBounds (atomOwner ⟨9130,by decide⟩) (atomSpan ⟨9130,by decide⟩) (atomLeft ⟨9130,by decide⟩) (atomRight ⟨9130,by decide⟩) := by
  have hs : atomSpan ⟨9130,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9130,by decide⟩ = (⟨3643,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9130,by decide⟩ = (⟨141482349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9130_0_0j0
  · exact n9130_0_0j1
  · exact n9130_0_0j2
  · exact n9130_0_0j3
  · exact n9130_0_0j4
  · exact n9130_0_0j5
  · exact n9130_0_0j6
  · exact n9130_0_0j7
  · exact n9130_0_0j8
  · exact n9130_0_0j9
  · exact n9130_0_0j10
private theorem n9131_0_0j0 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t0
private theorem n9131_0_0j1 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t1
private theorem n9131_0_0j2 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t2
private theorem n9131_0_0j3 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t3
private theorem n9131_0_0j5 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t5
private theorem n9131_0_0j6 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9131_0_0v (fun _ => activeSpan134) n9131_0_0t6
private theorem n9131_0_0j7 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t7
private theorem n9131_0_0j8 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t8
private theorem n9131_0_0j9 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9131_0_0v (by simp) n9131_0_0t9
private theorem n9131_0_0j4 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9131_valid endpointValue9132_valid endpointPass9131_4
private theorem n9131_0_0j10 : SpanFeatureComponent (atomOwner ⟨9131,by decide⟩) 134 (⟨141482349,209715200,by decide,by decide⟩ : ℚ) (⟨477510463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9131_valid endpointValue9132_valid endpointPass9131_10
theorem atomReplay9131 : Numerics.SpanFeatureBounds (atomOwner ⟨9131,by decide⟩) (atomSpan ⟨9131,by decide⟩) (atomLeft ⟨9131,by decide⟩) (atomRight ⟨9131,by decide⟩) := by
  have hs : atomSpan ⟨9131,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9131,by decide⟩ = (⟨141482349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9131,by decide⟩ = (⟨477510463,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9131_0_0j0
  · exact n9131_0_0j1
  · exact n9131_0_0j2
  · exact n9131_0_0j3
  · exact n9131_0_0j4
  · exact n9131_0_0j5
  · exact n9131_0_0j6
  · exact n9131_0_0j7
  · exact n9131_0_0j8
  · exact n9131_0_0j9
  · exact n9131_0_0j10
private theorem n9132_0_0j0 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t0
private theorem n9132_0_0j1 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t1
private theorem n9132_0_0j2 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t2
private theorem n9132_0_0j3 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t3
private theorem n9132_0_0j5 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t5
private theorem n9132_0_0j6 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9132_0_0v (fun _ => activeSpan134) n9132_0_0t6
private theorem n9132_0_0j7 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t7
private theorem n9132_0_0j8 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t8
private theorem n9132_0_0j9 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9132_0_0v (by simp) n9132_0_0t9
private theorem n9132_0_0j4 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9132_valid endpointValue9133_valid endpointPass9132_4
private theorem n9132_0_0j10 : SpanFeatureComponent (atomOwner ⟨9132,by decide⟩) 134 (⟨477510463,707788800,by decide,by decide⟩ : ℚ) (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9132_valid endpointValue9133_valid endpointPass9132_10
theorem atomReplay9132 : Numerics.SpanFeatureBounds (atomOwner ⟨9132,by decide⟩) (atomSpan ⟨9132,by decide⟩) (atomLeft ⟨9132,by decide⟩) (atomRight ⟨9132,by decide⟩) := by
  have hs : atomSpan ⟨9132,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9132,by decide⟩ = (⟨477510463,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9132,by decide⟩ = (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9132_0_0j0
  · exact n9132_0_0j1
  · exact n9132_0_0j2
  · exact n9132_0_0j3
  · exact n9132_0_0j4
  · exact n9132_0_0j5
  · exact n9132_0_0j6
  · exact n9132_0_0j7
  · exact n9132_0_0j8
  · exact n9132_0_0j9
  · exact n9132_0_0j10
private theorem n9133_0_0j0 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t0
private theorem n9133_0_0j1 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t1
private theorem n9133_0_0j2 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t2
private theorem n9133_0_0j3 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t3
private theorem n9133_0_0j5 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t5
private theorem n9133_0_0j6 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9133_0_0v (fun _ => activeSpan134) n9133_0_0t6
private theorem n9133_0_0j7 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t7
private theorem n9133_0_0j8 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t8
private theorem n9133_0_0j9 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9133_0_0v (by simp) n9133_0_0t9
private theorem n9133_0_0j4 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9133_valid endpointValue9134_valid endpointPass9133_4
private theorem n9133_0_0j10 : SpanFeatureComponent (atomOwner ⟨9133,by decide⟩) 134 (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) (⟨442153,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9133_valid endpointValue9134_valid endpointPass9133_10
theorem atomReplay9133 : Numerics.SpanFeatureBounds (atomOwner ⟨9133,by decide⟩) (atomSpan ⟨9133,by decide⟩) (atomLeft ⟨9133,by decide⟩) (atomRight ⟨9133,by decide⟩) := by
  have hs : atomSpan ⟨9133,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9133,by decide⟩ = (⟨764028641,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9133,by decide⟩ = (⟨442153,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9133_0_0j0
  · exact n9133_0_0j1
  · exact n9133_0_0j2
  · exact n9133_0_0j3
  · exact n9133_0_0j4
  · exact n9133_0_0j5
  · exact n9133_0_0j6
  · exact n9133_0_0j7
  · exact n9133_0_0j8
  · exact n9133_0_0j9
  · exact n9133_0_0j10
private theorem n9134_0_0j0 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t0
private theorem n9134_0_0j1 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t1
private theorem n9134_0_0j2 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t2
private theorem n9134_0_0j3 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t3
private theorem n9134_0_0j5 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t5
private theorem n9134_0_0j6 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9134_0_0v (fun _ => activeSpan134) n9134_0_0t6
private theorem n9134_0_0j7 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t7
private theorem n9134_0_0j8 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t8
private theorem n9134_0_0j9 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9134_0_0v (by simp) n9134_0_0t9
private theorem n9134_0_0j4 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9134_valid endpointValue9135_valid endpointPass9134_4
private theorem n9134_0_0j10 : SpanFeatureComponent (atomOwner ⟨9134,by decide⟩) 134 (⟨442153,655360,by decide,by decide⟩ : ℚ) (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9134_valid endpointValue9135_valid endpointPass9134_10
theorem atomReplay9134 : Numerics.SpanFeatureBounds (atomOwner ⟨9134,by decide⟩) (atomSpan ⟨9134,by decide⟩) (atomLeft ⟨9134,by decide⟩) (atomRight ⟨9134,by decide⟩) := by
  have hs : atomSpan ⟨9134,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9134,by decide⟩ = (⟨442153,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9134,by decide⟩ = (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9134_0_0j0
  · exact n9134_0_0j1
  · exact n9134_0_0j2
  · exact n9134_0_0j3
  · exact n9134_0_0j4
  · exact n9134_0_0j5
  · exact n9134_0_0j6
  · exact n9134_0_0j7
  · exact n9134_0_0j8
  · exact n9134_0_0j9
  · exact n9134_0_0j10
private theorem n9135_0_0j0 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t0
private theorem n9135_0_0j1 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t1
private theorem n9135_0_0j2 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t2
private theorem n9135_0_0j3 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t3
private theorem n9135_0_0j5 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t5
private theorem n9135_0_0j6 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9135_0_0v (fun _ => activeSpan134) n9135_0_0t6
private theorem n9135_0_0j7 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t7
private theorem n9135_0_0j8 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t8
private theorem n9135_0_0j9 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9135_0_0v (by simp) n9135_0_0t9
private theorem n9135_0_0j4 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9135_valid endpointValue9136_valid endpointPass9135_4
private theorem n9135_0_0j10 : SpanFeatureComponent (atomOwner ⟨9135,by decide⟩) 134 (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) (⟨477539621,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9135_valid endpointValue9136_valid endpointPass9135_10
theorem atomReplay9135 : Numerics.SpanFeatureBounds (atomOwner ⟨9135,by decide⟩) (atomSpan ⟨9135,by decide⟩) (atomLeft ⟨9135,by decide⟩) (atomRight ⟨9135,by decide⟩) := by
  have hs : atomSpan ⟨9135,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9135,by decide⟩ = (⟨3820259843,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9135,by decide⟩ = (⟨477539621,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9135_0_0j0
  · exact n9135_0_0j1
  · exact n9135_0_0j2
  · exact n9135_0_0j3
  · exact n9135_0_0j4
  · exact n9135_0_0j5
  · exact n9135_0_0j6
  · exact n9135_0_0j7
  · exact n9135_0_0j8
  · exact n9135_0_0j9
  · exact n9135_0_0j10
private theorem n9136_0_0j0 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t0
private theorem n9136_0_0j1 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t1
private theorem n9136_0_0j2 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t2
private theorem n9136_0_0j3 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t3
private theorem n9136_0_0j5 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t5
private theorem n9136_0_0j6 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9136_0_0v (fun _ => activeSpan134) n9136_0_0t6
private theorem n9136_0_0j7 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t7
private theorem n9136_0_0j8 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t8
private theorem n9136_0_0j9 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9136_0_0v (by simp) n9136_0_0t9
private theorem n9136_0_0j4 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9136_valid endpointValue9137_valid endpointPass9136_4
private theorem n9136_0_0j10 : SpanFeatureComponent (atomOwner ⟨9136,by decide⟩) 134 (⟨477539621,707788800,by decide,by decide⟩ : ℚ) (⟨141495307,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9136_valid endpointValue9137_valid endpointPass9136_10
theorem atomReplay9136 : Numerics.SpanFeatureBounds (atomOwner ⟨9136,by decide⟩) (atomSpan ⟨9136,by decide⟩) (atomLeft ⟨9136,by decide⟩) (atomRight ⟨9136,by decide⟩) := by
  have hs : atomSpan ⟨9136,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9136,by decide⟩ = (⟨477539621,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9136,by decide⟩ = (⟨141495307,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9136_0_0j0
  · exact n9136_0_0j1
  · exact n9136_0_0j2
  · exact n9136_0_0j3
  · exact n9136_0_0j4
  · exact n9136_0_0j5
  · exact n9136_0_0j6
  · exact n9136_0_0j7
  · exact n9136_0_0j8
  · exact n9136_0_0j9
  · exact n9136_0_0j10
private theorem n9137_0_0j0 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t0
private theorem n9137_0_0j1 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t1
private theorem n9137_0_0j2 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t2
private theorem n9137_0_0j3 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t3
private theorem n9137_0_0j5 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t5
private theorem n9137_0_0j6 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9137_0_0v (fun _ => activeSpan134) n9137_0_0t6
private theorem n9137_0_0j7 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t7
private theorem n9137_0_0j8 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t8
private theorem n9137_0_0j9 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9137_0_0v (by simp) n9137_0_0t9
private theorem n9137_0_0j4 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9137_valid endpointValue9138_valid endpointPass9137_4
private theorem n9137_0_0j10 : SpanFeatureComponent (atomOwner ⟨9137,by decide⟩) 134 (⟨141495307,209715200,by decide,by decide⟩ : ℚ) (⟨298471,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9137_valid endpointValue9138_valid endpointPass9137_10
theorem atomReplay9137 : Numerics.SpanFeatureBounds (atomOwner ⟨9137,by decide⟩) (atomSpan ⟨9137,by decide⟩) (atomLeft ⟨9137,by decide⟩) (atomRight ⟨9137,by decide⟩) := by
  have hs : atomSpan ⟨9137,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9137,by decide⟩ = (⟨141495307,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9137,by decide⟩ = (⟨298471,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9137_0_0j0
  · exact n9137_0_0j1
  · exact n9137_0_0j2
  · exact n9137_0_0j3
  · exact n9137_0_0j4
  · exact n9137_0_0j5
  · exact n9137_0_0j6
  · exact n9137_0_0j7
  · exact n9137_0_0j8
  · exact n9137_0_0j9
  · exact n9137_0_0j10
private theorem n9138_0_0j0 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t0
private theorem n9138_0_0j1 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t1
private theorem n9138_0_0j2 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t2
private theorem n9138_0_0j3 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t3
private theorem n9138_0_0j5 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t5
private theorem n9138_0_0j6 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9138_0_0v (fun _ => activeSpan134) n9138_0_0t6
private theorem n9138_0_0j7 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t7
private theorem n9138_0_0j8 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t8
private theorem n9138_0_0j9 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9138_0_0v (by simp) n9138_0_0t9
private theorem n9138_0_0j4 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9138_valid endpointValue9139_valid endpointPass9138_4
private theorem n9138_0_0j10 : SpanFeatureComponent (atomOwner ⟨9138,by decide⟩) 134 (⟨298471,442368,by decide,by decide⟩ : ℚ) (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9138_valid endpointValue9139_valid endpointPass9138_10
theorem atomReplay9138 : Numerics.SpanFeatureBounds (atomOwner ⟨9138,by decide⟩) (atomSpan ⟨9138,by decide⟩) (atomLeft ⟨9138,by decide⟩) (atomRight ⟨9138,by decide⟩) := by
  have hs : atomSpan ⟨9138,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9138,by decide⟩ = (⟨298471,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9138,by decide⟩ = (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9138_0_0j0
  · exact n9138_0_0j1
  · exact n9138_0_0j2
  · exact n9138_0_0j3
  · exact n9138_0_0j4
  · exact n9138_0_0j5
  · exact n9138_0_0j6
  · exact n9138_0_0j7
  · exact n9138_0_0j8
  · exact n9138_0_0j9
  · exact n9138_0_0j10
private theorem n9139_0_0j0 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t0
private theorem n9139_0_0j1 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t1
private theorem n9139_0_0j2 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t2
private theorem n9139_0_0j3 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t3
private theorem n9139_0_0j5 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t5
private theorem n9139_0_0j6 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9139_0_0v (fun _ => activeSpan134) n9139_0_0t6
private theorem n9139_0_0j7 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t7
private theorem n9139_0_0j8 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t8
private theorem n9139_0_0j9 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9139_0_0v (by simp) n9139_0_0t9
private theorem n9139_0_0j4 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9139_valid endpointValue9140_valid endpointPass9139_4
private theorem n9139_0_0j10 : SpanFeatureComponent (atomOwner ⟨9139,by decide⟩) 134 (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) (⟨17687673,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9139_valid endpointValue9140_valid endpointPass9139_10
theorem atomReplay9139 : Numerics.SpanFeatureBounds (atomOwner ⟨9139,by decide⟩) (atomSpan ⟨9139,by decide⟩) (atomLeft ⟨9139,by decide⟩) (atomRight ⟨9139,by decide⟩) := by
  have hs : atomSpan ⟨9139,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9139,by decide⟩ = (⟨764096699,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9139,by decide⟩ = (⟨17687673,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9139_0_0j0
  · exact n9139_0_0j1
  · exact n9139_0_0j2
  · exact n9139_0_0j3
  · exact n9139_0_0j4
  · exact n9139_0_0j5
  · exact n9139_0_0j6
  · exact n9139_0_0j7
  · exact n9139_0_0j8
  · exact n9139_0_0j9
  · exact n9139_0_0j10
private theorem n9140_0_0j0 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t0
private theorem n9140_0_0j1 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t1
private theorem n9140_0_0j2 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t2
private theorem n9140_0_0j3 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t3
private theorem n9140_0_0j5 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t5
private theorem n9140_0_0j6 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9140_0_0v (fun _ => activeSpan134) n9140_0_0t6
private theorem n9140_0_0j7 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t7
private theorem n9140_0_0j8 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t8
private theorem n9140_0_0j9 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9140_0_0v (by simp) n9140_0_0t9
private theorem n9140_0_0j4 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9140_valid endpointValue9141_valid endpointPass9140_4
private theorem n9140_0_0j10 : SpanFeatureComponent (atomOwner ⟨9140,by decide⟩) 134 (⟨17687673,26214400,by decide,by decide⟩ : ℚ) (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9140_valid endpointValue9141_valid endpointPass9140_10
theorem atomReplay9140 : Numerics.SpanFeatureBounds (atomOwner ⟨9140,by decide⟩) (atomSpan ⟨9140,by decide⟩) (atomLeft ⟨9140,by decide⟩) (atomRight ⟨9140,by decide⟩) := by
  have hs : atomSpan ⟨9140,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9140,by decide⟩ = (⟨17687673,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9140,by decide⟩ = (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9140_0_0j0
  · exact n9140_0_0j1
  · exact n9140_0_0j2
  · exact n9140_0_0j3
  · exact n9140_0_0j4
  · exact n9140_0_0j5
  · exact n9140_0_0j6
  · exact n9140_0_0j7
  · exact n9140_0_0j8
  · exact n9140_0_0j9
  · exact n9140_0_0j10
private theorem n9141_0_0j0 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t0
private theorem n9141_0_0j1 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t1
private theorem n9141_0_0j2 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t2
private theorem n9141_0_0j3 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t3
private theorem n9141_0_0j5 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t5
private theorem n9141_0_0j6 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9141_0_0v (fun _ => activeSpan134) n9141_0_0t6
private theorem n9141_0_0j7 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t7
private theorem n9141_0_0j8 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t8
private theorem n9141_0_0j9 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9141_0_0v (by simp) n9141_0_0t9
private theorem n9141_0_0j4 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9141_valid endpointValue9142_valid endpointPass9141_4
private theorem n9141_0_0j10 : SpanFeatureComponent (atomOwner ⟨9141,by decide⟩) 134 (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) (⟨59697541,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9141_valid endpointValue9142_valid endpointPass9141_10
theorem atomReplay9141 : Numerics.SpanFeatureBounds (atomOwner ⟨9141,by decide⟩) (atomSpan ⟨9141,by decide⟩) (atomLeft ⟨9141,by decide⟩) (atomRight ⟨9141,by decide⟩) := by
  have hs : atomSpan ⟨9141,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9141,by decide⟩ = (⟨3820590413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9141,by decide⟩ = (⟨59697541,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9141_0_0j0
  · exact n9141_0_0j1
  · exact n9141_0_0j2
  · exact n9141_0_0j3
  · exact n9141_0_0j4
  · exact n9141_0_0j5
  · exact n9141_0_0j6
  · exact n9141_0_0j7
  · exact n9141_0_0j8
  · exact n9141_0_0j9
  · exact n9141_0_0j10
private theorem n9142_0_0j0 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t0
private theorem n9142_0_0j1 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t1
private theorem n9142_0_0j2 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t2
private theorem n9142_0_0j3 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t3
private theorem n9142_0_0j5 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t5
private theorem n9142_0_0j6 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9142_0_0v (fun _ => activeSpan134) n9142_0_0t6
private theorem n9142_0_0j7 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t7
private theorem n9142_0_0j8 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t8
private theorem n9142_0_0j9 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9142_0_0v (by simp) n9142_0_0t9
private theorem n9142_0_0j4 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9142_valid endpointValue9143_valid endpointPass9142_4
private theorem n9142_0_0j10 : SpanFeatureComponent (atomOwner ⟨9142,by decide⟩) 134 (⟨59697541,88473600,by decide,by decide⟩ : ℚ) (⟨28301437,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9142_valid endpointValue9143_valid endpointPass9142_10
theorem atomReplay9142 : Numerics.SpanFeatureBounds (atomOwner ⟨9142,by decide⟩) (atomSpan ⟨9142,by decide⟩) (atomLeft ⟨9142,by decide⟩) (atomRight ⟨9142,by decide⟩) := by
  have hs : atomSpan ⟨9142,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9142,by decide⟩ = (⟨59697541,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9142,by decide⟩ = (⟨28301437,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9142_0_0j0
  · exact n9142_0_0j1
  · exact n9142_0_0j2
  · exact n9142_0_0j3
  · exact n9142_0_0j4
  · exact n9142_0_0j5
  · exact n9142_0_0j6
  · exact n9142_0_0j7
  · exact n9142_0_0j8
  · exact n9142_0_0j9
  · exact n9142_0_0j10
private theorem n9143_0_0j0 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t0
private theorem n9143_0_0j1 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t1
private theorem n9143_0_0j2 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t2
private theorem n9143_0_0j3 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t3
private theorem n9143_0_0j5 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t5
private theorem n9143_0_0j6 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9143_0_0v (fun _ => activeSpan134) n9143_0_0t6
private theorem n9143_0_0j7 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t7
private theorem n9143_0_0j8 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t8
private theorem n9143_0_0j9 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9143_0_0v (by simp) n9143_0_0t9
private theorem n9143_0_0j4 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9143_valid endpointValue9144_valid endpointPass9143_4
private theorem n9143_0_0j10 : SpanFeatureComponent (atomOwner ⟨9143,by decide⟩) 134 (⟨28301437,41943040,by decide,by decide⟩ : ℚ) (⟨95518613,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9143_valid endpointValue9144_valid endpointPass9143_10
theorem atomReplay9143 : Numerics.SpanFeatureBounds (atomOwner ⟨9143,by decide⟩) (atomSpan ⟨9143,by decide⟩) (atomLeft ⟨9143,by decide⟩) (atomRight ⟨9143,by decide⟩) := by
  have hs : atomSpan ⟨9143,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9143,by decide⟩ = (⟨28301437,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9143,by decide⟩ = (⟨95518613,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9143_0_0j0
  · exact n9143_0_0j1
  · exact n9143_0_0j2
  · exact n9143_0_0j3
  · exact n9143_0_0j4
  · exact n9143_0_0j5
  · exact n9143_0_0j6
  · exact n9143_0_0j7
  · exact n9143_0_0j8
  · exact n9143_0_0j9
  · exact n9143_0_0j10
private theorem n9144_0_0j0 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t0
private theorem n9144_0_0j1 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t1
private theorem n9144_0_0j2 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t2
private theorem n9144_0_0j3 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t3
private theorem n9144_0_0j5 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t5
private theorem n9144_0_0j6 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9144_0_0v (fun _ => activeSpan134) n9144_0_0t6
private theorem n9144_0_0j7 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t7
private theorem n9144_0_0j8 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t8
private theorem n9144_0_0j9 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9144_0_0v (by simp) n9144_0_0t9
private theorem n9144_0_0j4 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9144_valid endpointValue9145_valid endpointPass9144_4
private theorem n9144_0_0j10 : SpanFeatureComponent (atomOwner ⟨9144,by decide⟩) 134 (⟨95518613,141557760,by decide,by decide⟩ : ℚ) (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9144_valid endpointValue9145_valid endpointPass9144_10
theorem atomReplay9144 : Numerics.SpanFeatureBounds (atomOwner ⟨9144,by decide⟩) (atomSpan ⟨9144,by decide⟩) (atomLeft ⟨9144,by decide⟩) (atomRight ⟨9144,by decide⟩) := by
  have hs : atomSpan ⟨9144,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9144,by decide⟩ = (⟨95518613,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9144,by decide⟩ = (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9144_0_0j0
  · exact n9144_0_0j1
  · exact n9144_0_0j2
  · exact n9144_0_0j3
  · exact n9144_0_0j4
  · exact n9144_0_0j5
  · exact n9144_0_0j6
  · exact n9144_0_0j7
  · exact n9144_0_0j8
  · exact n9144_0_0j9
  · exact n9144_0_0j10
private theorem n9145_0_0j0 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t0
private theorem n9145_0_0j1 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t1
private theorem n9145_0_0j2 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t2
private theorem n9145_0_0j3 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t3
private theorem n9145_0_0j5 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t5
private theorem n9145_0_0j6 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9145_0_0v (fun _ => activeSpan134) n9145_0_0t6
private theorem n9145_0_0j7 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t7
private theorem n9145_0_0j8 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t8
private theorem n9145_0_0j9 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9145_0_0v (by simp) n9145_0_0t9
private theorem n9145_0_0j4 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9145_valid endpointValue9146_valid endpointPass9145_4
private theorem n9145_0_0j10 : SpanFeatureComponent (atomOwner ⟨9145,by decide⟩) 134 (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) (⟨34549,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9145_valid endpointValue9146_valid endpointPass9145_10
theorem atomReplay9145 : Numerics.SpanFeatureBounds (atomOwner ⟨9145,by decide⟩) (atomSpan ⟨9145,by decide⟩) (atomLeft ⟨9145,by decide⟩) (atomRight ⟨9145,by decide⟩) := by
  have hs : atomSpan ⟨9145,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9145,by decide⟩ = (⟨3820794193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9145,by decide⟩ = (⟨34549,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9145_0_0j0
  · exact n9145_0_0j1
  · exact n9145_0_0j2
  · exact n9145_0_0j3
  · exact n9145_0_0j4
  · exact n9145_0_0j5
  · exact n9145_0_0j6
  · exact n9145_0_0j7
  · exact n9145_0_0j8
  · exact n9145_0_0j9
  · exact n9145_0_0j10
private theorem n9146_0_0j0 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t0
private theorem n9146_0_0j1 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t1
private theorem n9146_0_0j2 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t2
private theorem n9146_0_0j3 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t3
private theorem n9146_0_0j5 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t5
private theorem n9146_0_0j6 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9146_0_0v (fun _ => activeSpan134) n9146_0_0t6
private theorem n9146_0_0j7 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t7
private theorem n9146_0_0j8 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t8
private theorem n9146_0_0j9 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9146_0_0v (by simp) n9146_0_0t9
private theorem n9146_0_0j4 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9146_valid endpointValue9147_valid endpointPass9146_4
private theorem n9146_0_0j10 : SpanFeatureComponent (atomOwner ⟨9146,by decide⟩) 134 (⟨34549,51200,by decide,by decide⟩ : ℚ) (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9146_valid endpointValue9147_valid endpointPass9146_10
theorem atomReplay9146 : Numerics.SpanFeatureBounds (atomOwner ⟨9146,by decide⟩) (atomSpan ⟨9146,by decide⟩) (atomLeft ⟨9146,by decide⟩) (atomRight ⟨9146,by decide⟩) := by
  have hs : atomSpan ⟨9146,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9146,by decide⟩ = (⟨34549,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9146,by decide⟩ = (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9146_0_0j0
  · exact n9146_0_0j1
  · exact n9146_0_0j2
  · exact n9146_0_0j3
  · exact n9146_0_0j4
  · exact n9146_0_0j5
  · exact n9146_0_0j6
  · exact n9146_0_0j7
  · exact n9146_0_0j8
  · exact n9146_0_0j9
  · exact n9146_0_0j10
private theorem n9147_0_0j0 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t0
private theorem n9147_0_0j1 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t1
private theorem n9147_0_0j2 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t2
private theorem n9147_0_0j3 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t3
private theorem n9147_0_0j5 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t5
private theorem n9147_0_0j6 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9147_0_0v (fun _ => activeSpan134) n9147_0_0t6
private theorem n9147_0_0j7 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t7
private theorem n9147_0_0j8 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t8
private theorem n9147_0_0j9 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9147_0_0v (by simp) n9147_0_0t9
private theorem n9147_0_0j4 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9147_valid endpointValue9148_valid endpointPass9147_4
private theorem n9147_0_0j10 : SpanFeatureComponent (atomOwner ⟨9147,by decide⟩) 134 (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) (⟨95523451,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9147_valid endpointValue9148_valid endpointPass9147_10
theorem atomReplay9147 : Numerics.SpanFeatureBounds (atomOwner ⟨9147,by decide⟩) (atomSpan ⟨9147,by decide⟩) (atomLeft ⟨9147,by decide⟩) (atomRight ⟨9147,by decide⟩) := by
  have hs : atomSpan ⟨9147,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9147,by decide⟩ = (⟨3820890959,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9147,by decide⟩ = (⟨95523451,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9147_0_0j0
  · exact n9147_0_0j1
  · exact n9147_0_0j2
  · exact n9147_0_0j3
  · exact n9147_0_0j4
  · exact n9147_0_0j5
  · exact n9147_0_0j6
  · exact n9147_0_0j7
  · exact n9147_0_0j8
  · exact n9147_0_0j9
  · exact n9147_0_0j10
private theorem n9148_0_0j0 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t0
private theorem n9148_0_0j1 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t1
private theorem n9148_0_0j2 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t2
private theorem n9148_0_0j3 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t3
private theorem n9148_0_0j5 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t5
private theorem n9148_0_0j6 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9148_0_0v (fun _ => activeSpan134) n9148_0_0t6
private theorem n9148_0_0j7 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t7
private theorem n9148_0_0j8 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t8
private theorem n9148_0_0j9 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9148_0_0v (by simp) n9148_0_0t9
private theorem n9148_0_0j4 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9148_valid endpointValue9149_valid endpointPass9148_4
private theorem n9148_0_0j10 : SpanFeatureComponent (atomOwner ⟨9148,by decide⟩) 134 (⟨95523451,141557760,by decide,by decide⟩ : ℚ) (⟨28303587,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9148_valid endpointValue9149_valid endpointPass9148_10
theorem atomReplay9148 : Numerics.SpanFeatureBounds (atomOwner ⟨9148,by decide⟩) (atomSpan ⟨9148,by decide⟩) (atomLeft ⟨9148,by decide⟩) (atomRight ⟨9148,by decide⟩) := by
  have hs : atomSpan ⟨9148,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9148,by decide⟩ = (⟨95523451,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9148,by decide⟩ = (⟨28303587,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9148_0_0j0
  · exact n9148_0_0j1
  · exact n9148_0_0j2
  · exact n9148_0_0j3
  · exact n9148_0_0j4
  · exact n9148_0_0j5
  · exact n9148_0_0j6
  · exact n9148_0_0j7
  · exact n9148_0_0j8
  · exact n9148_0_0j9
  · exact n9148_0_0j10
private theorem n9149_0_0j0 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t0
private theorem n9149_0_0j1 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t1
private theorem n9149_0_0j2 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t2
private theorem n9149_0_0j3 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t3
private theorem n9149_0_0j5 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t5
private theorem n9149_0_0j6 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9149_0_0v (fun _ => activeSpan134) n9149_0_0t6
private theorem n9149_0_0j7 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t7
private theorem n9149_0_0j8 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t8
private theorem n9149_0_0j9 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9149_0_0v (by simp) n9149_0_0t9
private theorem n9149_0_0j4 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9149_valid endpointValue9150_valid endpointPass9149_4
private theorem n9149_0_0j10 : SpanFeatureComponent (atomOwner ⟨9149,by decide⟩) 134 (⟨28303587,41943040,by decide,by decide⟩ : ℚ) (⟨59703587,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9149_valid endpointValue9150_valid endpointPass9149_10
theorem atomReplay9149 : Numerics.SpanFeatureBounds (atomOwner ⟨9149,by decide⟩) (atomSpan ⟨9149,by decide⟩) (atomLeft ⟨9149,by decide⟩) (atomRight ⟨9149,by decide⟩) := by
  have hs : atomSpan ⟨9149,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9149,by decide⟩ = (⟨28303587,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9149,by decide⟩ = (⟨59703587,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9149_0_0j0
  · exact n9149_0_0j1
  · exact n9149_0_0j2
  · exact n9149_0_0j3
  · exact n9149_0_0j4
  · exact n9149_0_0j5
  · exact n9149_0_0j6
  · exact n9149_0_0j7
  · exact n9149_0_0j8
  · exact n9149_0_0j9
  · exact n9149_0_0j10
private theorem n9150_0_0j0 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t0
private theorem n9150_0_0j1 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t1
private theorem n9150_0_0j2 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t2
private theorem n9150_0_0j3 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t3
private theorem n9150_0_0j5 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t5
private theorem n9150_0_0j6 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9150_0_0v (fun _ => activeSpan134) n9150_0_0t6
private theorem n9150_0_0j7 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t7
private theorem n9150_0_0j8 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t8
private theorem n9150_0_0j9 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9150_0_0v (by simp) n9150_0_0t9
private theorem n9150_0_0j4 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9150_valid endpointValue9151_valid endpointPass9150_4
private theorem n9150_0_0j10 : SpanFeatureComponent (atomOwner ⟨9150,by decide⟩) 134 (⟨59703587,88473600,by decide,by decide⟩ : ℚ) (⟨17690359,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9150_valid endpointValue9151_valid endpointPass9150_10
theorem atomReplay9150 : Numerics.SpanFeatureBounds (atomOwner ⟨9150,by decide⟩) (atomSpan ⟨9150,by decide⟩) (atomLeft ⟨9150,by decide⟩) (atomRight ⟨9150,by decide⟩) := by
  have hs : atomSpan ⟨9150,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9150,by decide⟩ = (⟨59703587,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9150,by decide⟩ = (⟨17690359,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9150_0_0j0
  · exact n9150_0_0j1
  · exact n9150_0_0j2
  · exact n9150_0_0j3
  · exact n9150_0_0j4
  · exact n9150_0_0j5
  · exact n9150_0_0j6
  · exact n9150_0_0j7
  · exact n9150_0_0j8
  · exact n9150_0_0j9
  · exact n9150_0_0j10
private theorem n9151_0_0j0 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t0
private theorem n9151_0_0j1 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t1
private theorem n9151_0_0j2 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t2
private theorem n9151_0_0j3 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t3
private theorem n9151_0_0j5 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t5
private theorem n9151_0_0j6 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9151_0_0v (fun _ => activeSpan134) n9151_0_0t6
private theorem n9151_0_0j7 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t7
private theorem n9151_0_0j8 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t8
private theorem n9151_0_0j9 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9151_0_0v (by simp) n9151_0_0t9
private theorem n9151_0_0j4 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9151_valid endpointValue9152_valid endpointPass9151_4
private theorem n9151_0_0j10 : SpanFeatureComponent (atomOwner ⟨9151,by decide⟩) 134 (⟨17690359,26214400,by decide,by decide⟩ : ℚ) (⟨1492657,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9151_valid endpointValue9152_valid endpointPass9151_10
theorem atomReplay9151 : Numerics.SpanFeatureBounds (atomOwner ⟨9151,by decide⟩) (atomSpan ⟨9151,by decide⟩) (atomLeft ⟨9151,by decide⟩) (atomRight ⟨9151,by decide⟩) := by
  have hs : atomSpan ⟨9151,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9151,by decide⟩ = (⟨17690359,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9151,by decide⟩ = (⟨1492657,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9151_0_0j0
  · exact n9151_0_0j1
  · exact n9151_0_0j2
  · exact n9151_0_0j3
  · exact n9151_0_0j4
  · exact n9151_0_0j5
  · exact n9151_0_0j6
  · exact n9151_0_0j7
  · exact n9151_0_0j8
  · exact n9151_0_0j9
  · exact n9151_0_0j10

theorem replayPart285 : CoversIndices AtomReplayed 9120 9152 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9120 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9120
  · intro h
    exact atomReplay9121
  · intro h
    exact atomReplay9122
  · intro h
    exact atomReplay9123
  · intro h
    exact atomReplay9124
  · intro h
    exact atomReplay9125
  · intro h
    exact atomReplay9126
  · intro h
    exact atomReplay9127
  · intro h
    exact atomReplay9128
  · intro h
    exact atomReplay9129
  · intro h
    exact atomReplay9130
  · intro h
    exact atomReplay9131
  · intro h
    exact atomReplay9132
  · intro h
    exact atomReplay9133
  · intro h
    exact atomReplay9134
  · intro h
    exact atomReplay9135
  · intro h
    exact atomReplay9136
  · intro h
    exact atomReplay9137
  · intro h
    exact atomReplay9138
  · intro h
    exact atomReplay9139
  · intro h
    exact atomReplay9140
  · intro h
    exact atomReplay9141
  · intro h
    exact atomReplay9142
  · intro h
    exact atomReplay9143
  · intro h
    exact atomReplay9144
  · intro h
    exact atomReplay9145
  · intro h
    exact atomReplay9146
  · intro h
    exact atomReplay9147
  · intro h
    exact atomReplay9148
  · intro h
    exact atomReplay9149
  · intro h
    exact atomReplay9150
  · intro h
    exact atomReplay9151
end Frankl.CertificateFeature
