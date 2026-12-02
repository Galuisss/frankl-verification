import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part300
import Frankl.CertificateFeatureReplay.Part298
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9600_0_0j0 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t0
private theorem n9600_0_0j1 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t1
private theorem n9600_0_0j2 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t2
private theorem n9600_0_0j3 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t3
private theorem n9600_0_0j5 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t5
private theorem n9600_0_0j6 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9600_0_0v (fun _ => activeSpan135) n9600_0_0t6
private theorem n9600_0_0j7 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t7
private theorem n9600_0_0j8 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t8
private theorem n9600_0_0j9 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9600_0_0v (by simp) n9600_0_0t9
private theorem n9600_0_0j4 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9600_valid endpointValue9601_valid endpointPass9600_4
private theorem n9600_0_0j10 : SpanFeatureComponent (atomOwner ⟨9600,by decide⟩) 135 (⟨445243,655360,by decide,by decide⟩ : ℚ) (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9600_valid endpointValue9601_valid endpointPass9600_10
theorem atomReplay9600 : Numerics.SpanFeatureBounds (atomOwner ⟨9600,by decide⟩) (atomSpan ⟨9600,by decide⟩) (atomLeft ⟨9600,by decide⟩) (atomRight ⟨9600,by decide⟩) := by
  have hs : atomSpan ⟨9600,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9600,by decide⟩ = (⟨445243,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9600,by decide⟩ = (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9600_0_0j0
  · exact n9600_0_0j1
  · exact n9600_0_0j2
  · exact n9600_0_0j3
  · exact n9600_0_0j4
  · exact n9600_0_0j5
  · exact n9600_0_0j6
  · exact n9600_0_0j7
  · exact n9600_0_0j8
  · exact n9600_0_0j9
  · exact n9600_0_0j10
private theorem n9601_0_0j0 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t0
private theorem n9601_0_0j1 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t1
private theorem n9601_0_0j2 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t2
private theorem n9601_0_0j3 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t3
private theorem n9601_0_0j5 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t5
private theorem n9601_0_0j6 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9601_0_0v (fun _ => activeSpan135) n9601_0_0t6
private theorem n9601_0_0j7 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t7
private theorem n9601_0_0j8 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t8
private theorem n9601_0_0j9 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9601_0_0v (by simp) n9601_0_0t9
private theorem n9601_0_0j4 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9601_valid endpointValue9602_valid endpointPass9601_4
private theorem n9601_0_0j10 : SpanFeatureComponent (atomOwner ⟨9601,by decide⟩) 135 (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9601_valid endpointValue9602_valid endpointPass9601_10
theorem atomReplay9601 : Numerics.SpanFeatureBounds (atomOwner ⟨9601,by decide⟩) (atomSpan ⟨9601,by decide⟩) (atomLeft ⟨9601,by decide⟩) (atomRight ⟨9601,by decide⟩) := by
  have hs : atomSpan ⟨9601,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9601,by decide⟩ = (⟨30775497911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9601,by decide⟩ = (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9601_0_0j0
  · exact n9601_0_0j1
  · exact n9601_0_0j2
  · exact n9601_0_0j3
  · exact n9601_0_0j4
  · exact n9601_0_0j5
  · exact n9601_0_0j6
  · exact n9601_0_0j7
  · exact n9601_0_0j8
  · exact n9601_0_0j9
  · exact n9601_0_0j10
private theorem n9602_0_0j0 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t0
private theorem n9602_0_0j1 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t1
private theorem n9602_0_0j2 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t2
private theorem n9602_0_0j3 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t3
private theorem n9602_0_0j5 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t5
private theorem n9602_0_0j6 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9602_0_0v (fun _ => activeSpan135) n9602_0_0t6
private theorem n9602_0_0j7 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t7
private theorem n9602_0_0j8 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t8
private theorem n9602_0_0j9 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9602_0_0v (by simp) n9602_0_0t9
private theorem n9602_0_0j4 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9602_valid endpointValue9603_valid endpointPass9602_4
private theorem n9602_0_0j10 : SpanFeatureComponent (atomOwner ⟨9602,by decide⟩) 135 (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9602_valid endpointValue9603_valid endpointPass9602_10
theorem atomReplay9602 : Numerics.SpanFeatureBounds (atomOwner ⟨9602,by decide⟩) (atomSpan ⟨9602,by decide⟩) (atomLeft ⟨9602,by decide⟩) (atomRight ⟨9602,by decide⟩) := by
  have hs : atomSpan ⟨9602,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9602,by decide⟩ = (⟨769394959,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9602,by decide⟩ = (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9602_0_0j0
  · exact n9602_0_0j1
  · exact n9602_0_0j2
  · exact n9602_0_0j3
  · exact n9602_0_0j4
  · exact n9602_0_0j5
  · exact n9602_0_0j6
  · exact n9602_0_0j7
  · exact n9602_0_0j8
  · exact n9602_0_0j9
  · exact n9602_0_0j10
private theorem n9603_0_0j0 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t0
private theorem n9603_0_0j1 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t1
private theorem n9603_0_0j2 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t2
private theorem n9603_0_0j3 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t3
private theorem n9603_0_0j5 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t5
private theorem n9603_0_0j6 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9603_0_0v (fun _ => activeSpan135) n9603_0_0t6
private theorem n9603_0_0j7 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t7
private theorem n9603_0_0j8 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t8
private theorem n9603_0_0j9 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9603_0_0v (by simp) n9603_0_0t9
private theorem n9603_0_0j4 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9603_valid endpointValue9604_valid endpointPass9603_4
private theorem n9603_0_0j10 : SpanFeatureComponent (atomOwner ⟨9603,by decide⟩) 135 (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) (⟨480881177,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9603_valid endpointValue9604_valid endpointPass9603_10
theorem atomReplay9603 : Numerics.SpanFeatureBounds (atomOwner ⟨9603,by decide⟩) (atomSpan ⟨9603,by decide⟩) (atomLeft ⟨9603,by decide⟩) (atomRight ⟨9603,by decide⟩) := by
  have hs : atomSpan ⟨9603,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9603,by decide⟩ = (⟨1139855463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9603,by decide⟩ = (⟨480881177,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9603_0_0j0
  · exact n9603_0_0j1
  · exact n9603_0_0j2
  · exact n9603_0_0j3
  · exact n9603_0_0j4
  · exact n9603_0_0j5
  · exact n9603_0_0j6
  · exact n9603_0_0j7
  · exact n9603_0_0j8
  · exact n9603_0_0j9
  · exact n9603_0_0j10
private theorem n9604_0_0j0 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t0
private theorem n9604_0_0j1 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t1
private theorem n9604_0_0j2 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t2
private theorem n9604_0_0j3 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t3
private theorem n9604_0_0j5 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t5
private theorem n9604_0_0j6 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9604_0_0v (fun _ => activeSpan135) n9604_0_0t6
private theorem n9604_0_0j7 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t7
private theorem n9604_0_0j8 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t8
private theorem n9604_0_0j9 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9604_0_0v (by simp) n9604_0_0t9
private theorem n9604_0_0j4 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9604_valid endpointValue9605_valid endpointPass9604_4
private theorem n9604_0_0j10 : SpanFeatureComponent (atomOwner ⟨9604,by decide⟩) 135 (⟨480881177,707788800,by decide,by decide⟩ : ℚ) (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9604_valid endpointValue9605_valid endpointPass9604_10
theorem atomReplay9604 : Numerics.SpanFeatureBounds (atomOwner ⟨9604,by decide⟩) (atomSpan ⟨9604,by decide⟩) (atomLeft ⟨9604,by decide⟩) (atomRight ⟨9604,by decide⟩) := by
  have hs : atomSpan ⟨9604,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9604,by decide⟩ = (⟨480881177,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9604,by decide⟩ = (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9604_0_0j0
  · exact n9604_0_0j1
  · exact n9604_0_0j2
  · exact n9604_0_0j3
  · exact n9604_0_0j4
  · exact n9604_0_0j5
  · exact n9604_0_0j6
  · exact n9604_0_0j7
  · exact n9604_0_0j8
  · exact n9604_0_0j9
  · exact n9604_0_0j10
private theorem n9605_0_0j0 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t0
private theorem n9605_0_0j1 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t1
private theorem n9605_0_0j2 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t2
private theorem n9605_0_0j3 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t3
private theorem n9605_0_0j5 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t5
private theorem n9605_0_0j6 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9605_0_0v (fun _ => activeSpan135) n9605_0_0t6
private theorem n9605_0_0j7 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t7
private theorem n9605_0_0j8 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t8
private theorem n9605_0_0j9 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9605_0_0v (by simp) n9605_0_0t9
private theorem n9605_0_0j4 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9605_valid endpointValue9606_valid endpointPass9605_4
private theorem n9605_0_0j10 : SpanFeatureComponent (atomOwner ⟨9605,by decide⟩) 135 (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) (⟨142486051,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9605_valid endpointValue9606_valid endpointPass9605_10
theorem atomReplay9605 : Numerics.SpanFeatureBounds (atomOwner ⟨9605,by decide⟩) (atomSpan ⟨9605,by decide⟩) (atomLeft ⟨9605,by decide⟩) (atomRight ⟨9605,by decide⟩) := by
  have hs : atomSpan ⟨9605,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9605,by decide⟩ = (⟨6155338367,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9605,by decide⟩ = (⟨142486051,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9605_0_0j0
  · exact n9605_0_0j1
  · exact n9605_0_0j2
  · exact n9605_0_0j3
  · exact n9605_0_0j4
  · exact n9605_0_0j5
  · exact n9605_0_0j6
  · exact n9605_0_0j7
  · exact n9605_0_0j8
  · exact n9605_0_0j9
  · exact n9605_0_0j10
private theorem n9606_0_0j0 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t0
private theorem n9606_0_0j1 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t1
private theorem n9606_0_0j2 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t2
private theorem n9606_0_0j3 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t3
private theorem n9606_0_0j5 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t5
private theorem n9606_0_0j6 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9606_0_0v (fun _ => activeSpan135) n9606_0_0t6
private theorem n9606_0_0j7 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t7
private theorem n9606_0_0j8 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t8
private theorem n9606_0_0j9 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9606_0_0v (by simp) n9606_0_0t9
private theorem n9606_0_0j4 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9606_valid endpointValue9607_valid endpointPass9606_4
private theorem n9606_0_0j10 : SpanFeatureComponent (atomOwner ⟨9606,by decide⟩) 135 (⟨142486051,209715200,by decide,by decide⟩ : ℚ) (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9606_valid endpointValue9607_valid endpointPass9606_10
theorem atomReplay9606 : Numerics.SpanFeatureBounds (atomOwner ⟨9606,by decide⟩) (atomSpan ⟨9606,by decide⟩) (atomLeft ⟨9606,by decide⟩) (atomRight ⟨9606,by decide⟩) := by
  have hs : atomSpan ⟨9606,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9606,by decide⟩ = (⟨142486051,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9606,by decide⟩ = (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9606_0_0j0
  · exact n9606_0_0j1
  · exact n9606_0_0j2
  · exact n9606_0_0j3
  · exact n9606_0_0j4
  · exact n9606_0_0j5
  · exact n9606_0_0j6
  · exact n9606_0_0j7
  · exact n9606_0_0j8
  · exact n9606_0_0j9
  · exact n9606_0_0j10
private theorem n9607_0_0j0 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t0
private theorem n9607_0_0j1 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t1
private theorem n9607_0_0j2 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t2
private theorem n9607_0_0j3 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t3
private theorem n9607_0_0j5 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t5
private theorem n9607_0_0j6 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9607_0_0v (fun _ => activeSpan135) n9607_0_0t6
private theorem n9607_0_0j7 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t7
private theorem n9607_0_0j8 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t8
private theorem n9607_0_0j9 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9607_0_0v (by simp) n9607_0_0t9
private theorem n9607_0_0j4 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9607_valid endpointValue9608_valid endpointPass9607_4
private theorem n9607_0_0j10 : SpanFeatureComponent (atomOwner ⟨9607,by decide⟩) 135 (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) (⟨939257,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9607_valid endpointValue9608_valid endpointPass9607_10
theorem atomReplay9607 : Numerics.SpanFeatureBounds (atomOwner ⟨9607,by decide⟩) (atomSpan ⟨9607,by decide⟩) (atomLeft ⟨9607,by decide⟩) (atomRight ⟨9607,by decide⟩) := by
  have hs : atomSpan ⟨9607,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9607,by decide⟩ = (⟨6155456173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9607,by decide⟩ = (⟨939257,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9607_0_0j0
  · exact n9607_0_0j1
  · exact n9607_0_0j2
  · exact n9607_0_0j3
  · exact n9607_0_0j4
  · exact n9607_0_0j5
  · exact n9607_0_0j6
  · exact n9607_0_0j7
  · exact n9607_0_0j8
  · exact n9607_0_0j9
  · exact n9607_0_0j10
private theorem n9608_0_0j0 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t0
private theorem n9608_0_0j1 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t1
private theorem n9608_0_0j2 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t2
private theorem n9608_0_0j3 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t3
private theorem n9608_0_0j5 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t5
private theorem n9608_0_0j6 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9608_0_0v (fun _ => activeSpan135) n9608_0_0t6
private theorem n9608_0_0j7 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t7
private theorem n9608_0_0j8 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t8
private theorem n9608_0_0j9 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9608_0_0v (by simp) n9608_0_0t9
private theorem n9608_0_0j4 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9608_valid endpointValue9609_valid endpointPass9608_4
private theorem n9608_0_0j10 : SpanFeatureComponent (atomOwner ⟨9608,by decide⟩) 135 (⟨939257,1382400,by decide,by decide⟩ : ℚ) (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9608_valid endpointValue9609_valid endpointPass9608_10
theorem atomReplay9608 : Numerics.SpanFeatureBounds (atomOwner ⟨9608,by decide⟩) (atomSpan ⟨9608,by decide⟩) (atomLeft ⟨9608,by decide⟩) (atomRight ⟨9608,by decide⟩) := by
  have hs : atomSpan ⟨9608,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9608,by decide⟩ = (⟨939257,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9608,by decide⟩ = (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9608_0_0j0
  · exact n9608_0_0j1
  · exact n9608_0_0j2
  · exact n9608_0_0j3
  · exact n9608_0_0j4
  · exact n9608_0_0j5
  · exact n9608_0_0j6
  · exact n9608_0_0j7
  · exact n9608_0_0j8
  · exact n9608_0_0j9
  · exact n9608_0_0j10
private theorem n9609_0_0j0 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t0
private theorem n9609_0_0j1 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t1
private theorem n9609_0_0j2 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t2
private theorem n9609_0_0j3 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t3
private theorem n9609_0_0j5 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t5
private theorem n9609_0_0j6 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9609_0_0v (fun _ => activeSpan135) n9609_0_0t6
private theorem n9609_0_0j7 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t7
private theorem n9609_0_0j8 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t8
private theorem n9609_0_0j9 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9609_0_0v (by simp) n9609_0_0t9
private theorem n9609_0_0j4 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9609_valid endpointValue9610_valid endpointPass9609_4
private theorem n9609_0_0j10 : SpanFeatureComponent (atomOwner ⟨9609,by decide⟩) 135 (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9609_valid endpointValue9610_valid endpointPass9609_10
theorem atomReplay9609 : Numerics.SpanFeatureBounds (atomOwner ⟨9609,by decide⟩) (atomSpan ⟨9609,by decide⟩) (atomLeft ⟨9609,by decide⟩) (atomRight ⟨9609,by decide⟩) := by
  have hs : atomSpan ⟨9609,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9609,by decide⟩ = (⟨1139920909,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9609,by decide⟩ = (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9609_0_0j0
  · exact n9609_0_0j1
  · exact n9609_0_0j2
  · exact n9609_0_0j3
  · exact n9609_0_0j4
  · exact n9609_0_0j5
  · exact n9609_0_0j6
  · exact n9609_0_0j7
  · exact n9609_0_0j8
  · exact n9609_0_0j9
  · exact n9609_0_0j10
private theorem n9610_0_0j0 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t0
private theorem n9610_0_0j1 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t1
private theorem n9610_0_0j2 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t2
private theorem n9610_0_0j3 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t3
private theorem n9610_0_0j5 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t5
private theorem n9610_0_0j6 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9610_0_0v (fun _ => activeSpan135) n9610_0_0t6
private theorem n9610_0_0j7 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t7
private theorem n9610_0_0j8 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t8
private theorem n9610_0_0j9 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9610_0_0v (by simp) n9610_0_0t9
private theorem n9610_0_0j4 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9610_valid endpointValue9611_valid endpointPass9610_4
private theorem n9610_0_0j10 : SpanFeatureComponent (atomOwner ⟨9610,by decide⟩) 135 (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9610_valid endpointValue9611_valid endpointPass9610_10
theorem atomReplay9610 : Numerics.SpanFeatureBounds (atomOwner ⟨9610,by decide⟩) (atomSpan ⟨9610,by decide⟩) (atomLeft ⟨9610,by decide⟩) (atomRight ⟨9610,by decide⟩) := by
  have hs : atomSpan ⟨9610,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9610,by decide⟩ = (⟨769453859,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9610,by decide⟩ = (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9610_0_0j0
  · exact n9610_0_0j1
  · exact n9610_0_0j2
  · exact n9610_0_0j3
  · exact n9610_0_0j4
  · exact n9610_0_0j5
  · exact n9610_0_0j6
  · exact n9610_0_0j7
  · exact n9610_0_0j8
  · exact n9610_0_0j9
  · exact n9610_0_0j10
private theorem n9611_0_0j0 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t0
private theorem n9611_0_0j1 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t1
private theorem n9611_0_0j2 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t2
private theorem n9611_0_0j3 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t3
private theorem n9611_0_0j5 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t5
private theorem n9611_0_0j6 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9611_0_0v (fun _ => activeSpan135) n9611_0_0t6
private theorem n9611_0_0j7 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t7
private theorem n9611_0_0j8 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t8
private theorem n9611_0_0j9 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9611_0_0v (by simp) n9611_0_0t9
private theorem n9611_0_0j4 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9611_valid endpointValue9612_valid endpointPass9611_4
private theorem n9611_0_0j10 : SpanFeatureComponent (atomOwner ⟨9611,by decide⟩) 135 (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) (⟨3562353,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9611_valid endpointValue9612_valid endpointPass9611_10
theorem atomReplay9611 : Numerics.SpanFeatureBounds (atomOwner ⟨9611,by decide⟩) (atomSpan ⟨9611,by decide⟩) (atomLeft ⟨9611,by decide⟩) (atomRight ⟨9611,by decide⟩) := by
  have hs : atomSpan ⟨9611,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9611,by decide⟩ = (⟨30778442821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9611,by decide⟩ = (⟨3562353,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9611_0_0j0
  · exact n9611_0_0j1
  · exact n9611_0_0j2
  · exact n9611_0_0j3
  · exact n9611_0_0j4
  · exact n9611_0_0j5
  · exact n9611_0_0j6
  · exact n9611_0_0j7
  · exact n9611_0_0j8
  · exact n9611_0_0j9
  · exact n9611_0_0j10
private theorem n9612_0_0j0 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t0
private theorem n9612_0_0j1 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t1
private theorem n9612_0_0j2 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t2
private theorem n9612_0_0j3 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t3
private theorem n9612_0_0j5 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t5
private theorem n9612_0_0j6 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9612_0_0v (fun _ => activeSpan135) n9612_0_0t6
private theorem n9612_0_0j7 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t7
private theorem n9612_0_0j8 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t8
private theorem n9612_0_0j9 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9612_0_0v (by simp) n9612_0_0t9
private theorem n9612_0_0j4 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9612_valid endpointValue9613_valid endpointPass9612_4
private theorem n9612_0_0j10 : SpanFeatureComponent (atomOwner ⟨9612,by decide⟩) 135 (⟨3562353,5242880,by decide,by decide⟩ : ℚ) (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9612_valid endpointValue9613_valid endpointPass9612_10
theorem atomReplay9612 : Numerics.SpanFeatureBounds (atomOwner ⟨9612,by decide⟩) (atomSpan ⟨9612,by decide⟩) (atomLeft ⟨9612,by decide⟩) (atomRight ⟨9612,by decide⟩) := by
  have hs : atomSpan ⟨9612,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9612,by decide⟩ = (⟨3562353,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9612,by decide⟩ = (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9612_0_0j0
  · exact n9612_0_0j1
  · exact n9612_0_0j2
  · exact n9612_0_0j3
  · exact n9612_0_0j4
  · exact n9612_0_0j5
  · exact n9612_0_0j6
  · exact n9612_0_0j7
  · exact n9612_0_0j8
  · exact n9612_0_0j9
  · exact n9612_0_0j10
private theorem n9613_0_0j0 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t0
private theorem n9613_0_0j1 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t1
private theorem n9613_0_0j2 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t2
private theorem n9613_0_0j3 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t3
private theorem n9613_0_0j5 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t5
private theorem n9613_0_0j6 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9613_0_0v (fun _ => activeSpan135) n9613_0_0t6
private theorem n9613_0_0j7 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t7
private theorem n9613_0_0j8 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t8
private theorem n9613_0_0j9 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9613_0_0v (by simp) n9613_0_0t9
private theorem n9613_0_0j4 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9613_valid endpointValue9614_valid endpointPass9613_4
private theorem n9613_0_0j10 : SpanFeatureComponent (atomOwner ⟨9613,by decide⟩) 135 (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9613_valid endpointValue9614_valid endpointPass9613_10
theorem atomReplay9613 : Numerics.SpanFeatureBounds (atomOwner ⟨9613,by decide⟩) (atomSpan ⟨9613,by decide⟩) (atomLeft ⟨9613,by decide⟩) (atomRight ⟨9613,by decide⟩) := by
  have hs : atomSpan ⟨9613,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9613,by decide⟩ = (⟨30779015651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9613,by decide⟩ = (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9613_0_0j0
  · exact n9613_0_0j1
  · exact n9613_0_0j2
  · exact n9613_0_0j3
  · exact n9613_0_0j4
  · exact n9613_0_0j5
  · exact n9613_0_0j6
  · exact n9613_0_0j7
  · exact n9613_0_0j8
  · exact n9613_0_0j9
  · exact n9613_0_0j10
private theorem n9614_0_0j0 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t0
private theorem n9614_0_0j1 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t1
private theorem n9614_0_0j2 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t2
private theorem n9614_0_0j3 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t3
private theorem n9614_0_0j5 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t5
private theorem n9614_0_0j6 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9614_0_0v (fun _ => activeSpan135) n9614_0_0t6
private theorem n9614_0_0j7 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t7
private theorem n9614_0_0j8 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t8
private theorem n9614_0_0j9 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9614_0_0v (by simp) n9614_0_0t9
private theorem n9614_0_0j4 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9614_valid endpointValue9615_valid endpointPass9614_4
private theorem n9614_0_0j10 : SpanFeatureComponent (atomOwner ⟨9614,by decide⟩) 135 (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) (⟨227996911,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9614_valid endpointValue9615_valid endpointPass9614_10
theorem atomReplay9614 : Numerics.SpanFeatureBounds (atomOwner ⟨9614,by decide⟩) (atomSpan ⟨9614,by decide⟩) (atomLeft ⟨9614,by decide⟩) (atomRight ⟨9614,by decide⟩) := by
  have hs : atomSpan ⟨9614,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9614,by decide⟩ = (⟨3847412501,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9614,by decide⟩ = (⟨227996911,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9614_0_0j0
  · exact n9614_0_0j1
  · exact n9614_0_0j2
  · exact n9614_0_0j3
  · exact n9614_0_0j4
  · exact n9614_0_0j5
  · exact n9614_0_0j6
  · exact n9614_0_0j7
  · exact n9614_0_0j8
  · exact n9614_0_0j9
  · exact n9614_0_0j10
private theorem n9615_0_0j0 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t0
private theorem n9615_0_0j1 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t1
private theorem n9615_0_0j2 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t2
private theorem n9615_0_0j3 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t3
private theorem n9615_0_0j5 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t5
private theorem n9615_0_0j6 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9615_0_0v (fun _ => activeSpan135) n9615_0_0t6
private theorem n9615_0_0j7 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t7
private theorem n9615_0_0j8 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t8
private theorem n9615_0_0j9 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9615_0_0v (by simp) n9615_0_0t9
private theorem n9615_0_0j4 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9615_valid endpointValue9616_valid endpointPass9615_4
private theorem n9615_0_0j10 : SpanFeatureComponent (atomOwner ⟨9615,by decide⟩) 135 (⟨227996911,335544320,by decide,by decide⟩ : ℚ) (⟨60116923,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9615_valid endpointValue9616_valid endpointPass9615_10
theorem atomReplay9615 : Numerics.SpanFeatureBounds (atomOwner ⟨9615,by decide⟩) (atomSpan ⟨9615,by decide⟩) (atomLeft ⟨9615,by decide⟩) (atomRight ⟨9615,by decide⟩) := by
  have hs : atomSpan ⟨9615,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9615,by decide⟩ = (⟨227996911,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9615,by decide⟩ = (⟨60116923,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9615_0_0j0
  · exact n9615_0_0j1
  · exact n9615_0_0j2
  · exact n9615_0_0j3
  · exact n9615_0_0j4
  · exact n9615_0_0j5
  · exact n9615_0_0j6
  · exact n9615_0_0j7
  · exact n9615_0_0j8
  · exact n9615_0_0j9
  · exact n9615_0_0j10
private theorem n9616_0_0j0 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t0
private theorem n9616_0_0j1 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t1
private theorem n9616_0_0j2 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t2
private theorem n9616_0_0j3 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t3
private theorem n9616_0_0j5 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t5
private theorem n9616_0_0j6 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9616_0_0v (fun _ => activeSpan135) n9616_0_0t6
private theorem n9616_0_0j7 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t7
private theorem n9616_0_0j8 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t8
private theorem n9616_0_0j9 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9616_0_0v (by simp) n9616_0_0t9
private theorem n9616_0_0j4 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9616_valid endpointValue9617_valid endpointPass9616_4
private theorem n9616_0_0j10 : SpanFeatureComponent (atomOwner ⟨9616,by decide⟩) 135 (⟨60116923,88473600,by decide,by decide⟩ : ℚ) (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9616_valid endpointValue9617_valid endpointPass9616_10
theorem atomReplay9616 : Numerics.SpanFeatureBounds (atomOwner ⟨9616,by decide⟩) (atomSpan ⟨9616,by decide⟩) (atomLeft ⟨9616,by decide⟩) (atomRight ⟨9616,by decide⟩) := by
  have hs : atomSpan ⟨9616,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9616,by decide⟩ = (⟨60116923,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9616,by decide⟩ = (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9616_0_0j0
  · exact n9616_0_0j1
  · exact n9616_0_0j2
  · exact n9616_0_0j3
  · exact n9616_0_0j4
  · exact n9616_0_0j5
  · exact n9616_0_0j6
  · exact n9616_0_0j7
  · exact n9616_0_0j8
  · exact n9616_0_0j9
  · exact n9616_0_0j10
private theorem n9617_0_0j0 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t0
private theorem n9617_0_0j1 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t1
private theorem n9617_0_0j2 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t2
private theorem n9617_0_0j3 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t3
private theorem n9617_0_0j5 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t5
private theorem n9617_0_0j6 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9617_0_0v (fun _ => activeSpan135) n9617_0_0t6
private theorem n9617_0_0j7 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t7
private theorem n9617_0_0j8 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t8
private theorem n9617_0_0j9 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9617_0_0v (by simp) n9617_0_0t9
private theorem n9617_0_0j4 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9617_valid endpointValue9618_valid endpointPass9617_4
private theorem n9617_0_0j10 : SpanFeatureComponent (atomOwner ⟨9617,by decide⟩) 135 (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) (⟨142501961,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9617_valid endpointValue9618_valid endpointPass9617_10
theorem atomReplay9617 : Numerics.SpanFeatureBounds (atomOwner ⟨9617,by decide⟩) (atomSpan ⟨9617,by decide⟩) (atomLeft ⟨9617,by decide⟩) (atomRight ⟨9617,by decide⟩) := by
  have hs : atomSpan ⟨9617,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9617,by decide⟩ = (⟨1231205791,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9617,by decide⟩ = (⟨142501961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9617_0_0j0
  · exact n9617_0_0j1
  · exact n9617_0_0j2
  · exact n9617_0_0j3
  · exact n9617_0_0j4
  · exact n9617_0_0j5
  · exact n9617_0_0j6
  · exact n9617_0_0j7
  · exact n9617_0_0j8
  · exact n9617_0_0j9
  · exact n9617_0_0j10
private theorem n9618_0_0j0 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t0
private theorem n9618_0_0j1 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t1
private theorem n9618_0_0j2 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t2
private theorem n9618_0_0j3 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t3
private theorem n9618_0_0j5 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t5
private theorem n9618_0_0j6 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9618_0_0v (fun _ => activeSpan135) n9618_0_0t6
private theorem n9618_0_0j7 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t7
private theorem n9618_0_0j8 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t8
private theorem n9618_0_0j9 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9618_0_0v (by simp) n9618_0_0t9
private theorem n9618_0_0j4 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9618_valid endpointValue9619_valid endpointPass9618_4
private theorem n9618_0_0j10 : SpanFeatureComponent (atomOwner ⟨9618,by decide⟩) 135 (⟨142501961,209715200,by decide,by decide⟩ : ℚ) (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9618_valid endpointValue9619_valid endpointPass9618_10
theorem atomReplay9618 : Numerics.SpanFeatureBounds (atomOwner ⟨9618,by decide⟩) (atomSpan ⟨9618,by decide⟩) (atomLeft ⟨9618,by decide⟩) (atomRight ⟨9618,by decide⟩) := by
  have hs : atomSpan ⟨9618,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9618,by decide⟩ = (⟨142501961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9618,by decide⟩ = (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9618_0_0j0
  · exact n9618_0_0j1
  · exact n9618_0_0j2
  · exact n9618_0_0j3
  · exact n9618_0_0j4
  · exact n9618_0_0j5
  · exact n9618_0_0j6
  · exact n9618_0_0j7
  · exact n9618_0_0j8
  · exact n9618_0_0j9
  · exact n9618_0_0j10
private theorem n9619_0_0j0 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t0
private theorem n9619_0_0j1 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t1
private theorem n9619_0_0j2 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t2
private theorem n9619_0_0j3 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t3
private theorem n9619_0_0j5 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t5
private theorem n9619_0_0j6 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9619_0_0v (fun _ => activeSpan135) n9619_0_0t6
private theorem n9619_0_0j7 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t7
private theorem n9619_0_0j8 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t8
private theorem n9619_0_0j9 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9619_0_0v (by simp) n9619_0_0t9
private theorem n9619_0_0j4 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9619_valid endpointValue9620_valid endpointPass9619_4
private theorem n9619_0_0j10 : SpanFeatureComponent (atomOwner ⟨9619,by decide⟩) 135 (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) (⟨96190553,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9619_valid endpointValue9620_valid endpointPass9619_10
theorem atomReplay9619 : Numerics.SpanFeatureBounds (atomOwner ⟨9619,by decide⟩) (atomSpan ⟨9619,by decide⟩) (atomLeft ⟨9619,by decide⟩) (atomRight ⟨9619,by decide⟩) := by
  have hs : atomSpan ⟨9619,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9619,by decide⟩ = (⟨30780700973,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9619,by decide⟩ = (⟨96190553,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9619_0_0j0
  · exact n9619_0_0j1
  · exact n9619_0_0j2
  · exact n9619_0_0j3
  · exact n9619_0_0j4
  · exact n9619_0_0j5
  · exact n9619_0_0j6
  · exact n9619_0_0j7
  · exact n9619_0_0j8
  · exact n9619_0_0j9
  · exact n9619_0_0j10
private theorem n9620_0_0j0 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t0
private theorem n9620_0_0j1 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t1
private theorem n9620_0_0j2 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t2
private theorem n9620_0_0j3 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t3
private theorem n9620_0_0j5 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t5
private theorem n9620_0_0j6 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9620_0_0v (fun _ => activeSpan135) n9620_0_0t6
private theorem n9620_0_0j7 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t7
private theorem n9620_0_0j8 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t8
private theorem n9620_0_0j9 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9620_0_0v (by simp) n9620_0_0t9
private theorem n9620_0_0j4 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9620_valid endpointValue9621_valid endpointPass9620_4
private theorem n9620_0_0j10 : SpanFeatureComponent (atomOwner ⟨9620,by decide⟩) 135 (⟨96190553,141557760,by decide,by decide⟩ : ℚ) (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9620_valid endpointValue9621_valid endpointPass9620_10
theorem atomReplay9620 : Numerics.SpanFeatureBounds (atomOwner ⟨9620,by decide⟩) (atomSpan ⟨9620,by decide⟩) (atomLeft ⟨9620,by decide⟩) (atomRight ⟨9620,by decide⟩) := by
  have hs : atomSpan ⟨9620,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9620,by decide⟩ = (⟨96190553,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9620,by decide⟩ = (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9620_0_0j0
  · exact n9620_0_0j1
  · exact n9620_0_0j2
  · exact n9620_0_0j3
  · exact n9620_0_0j4
  · exact n9620_0_0j5
  · exact n9620_0_0j6
  · exact n9620_0_0j7
  · exact n9620_0_0j8
  · exact n9620_0_0j9
  · exact n9620_0_0j10
private theorem n9621_0_0j0 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t0
private theorem n9621_0_0j1 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t1
private theorem n9621_0_0j2 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t2
private theorem n9621_0_0j3 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t3
private theorem n9621_0_0j5 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t5
private theorem n9621_0_0j6 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9621_0_0v (fun _ => activeSpan135) n9621_0_0t6
private theorem n9621_0_0j7 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t7
private theorem n9621_0_0j8 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t8
private theorem n9621_0_0j9 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9621_0_0v (by simp) n9621_0_0t9
private theorem n9621_0_0j4 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9621_valid endpointValue9622_valid endpointPass9621_4
private theorem n9621_0_0j10 : SpanFeatureComponent (atomOwner ⟨9621,by decide⟩) 135 (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9621_valid endpointValue9622_valid endpointPass9621_10
theorem atomReplay9621 : Numerics.SpanFeatureBounds (atomOwner ⟨9621,by decide⟩) (atomSpan ⟨9621,by decide⟩) (atomLeft ⟨9621,by decide⟩) (atomRight ⟨9621,by decide⟩) := by
  have hs : atomSpan ⟨9621,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9621,by decide⟩ = (⟨1140046353,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9621,by decide⟩ = (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9621_0_0j0
  · exact n9621_0_0j1
  · exact n9621_0_0j2
  · exact n9621_0_0j3
  · exact n9621_0_0j4
  · exact n9621_0_0j5
  · exact n9621_0_0j6
  · exact n9621_0_0j7
  · exact n9621_0_0j8
  · exact n9621_0_0j9
  · exact n9621_0_0j10
private theorem n9622_0_0j0 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t0
private theorem n9622_0_0j1 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t1
private theorem n9622_0_0j2 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t2
private theorem n9622_0_0j3 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t3
private theorem n9622_0_0j5 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t5
private theorem n9622_0_0j6 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9622_0_0v (fun _ => activeSpan135) n9622_0_0t6
private theorem n9622_0_0j7 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t7
private theorem n9622_0_0j8 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t8
private theorem n9622_0_0j9 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9622_0_0v (by simp) n9622_0_0t9
private theorem n9622_0_0j4 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9622_valid endpointValue9623_valid endpointPass9622_4
private theorem n9622_0_0j10 : SpanFeatureComponent (atomOwner ⟨9622,by decide⟩) 135 (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9622_valid endpointValue9623_valid endpointPass9622_10
theorem atomReplay9622 : Numerics.SpanFeatureBounds (atomOwner ⟨9622,by decide⟩) (atomSpan ⟨9622,by decide⟩) (atomLeft ⟨9622,by decide⟩) (atomRight ⟨9622,by decide⟩) := by
  have hs : atomSpan ⟨9622,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9622,by decide⟩ = (⟨769538117,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9622,by decide⟩ = (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9622_0_0j0
  · exact n9622_0_0j1
  · exact n9622_0_0j2
  · exact n9622_0_0j3
  · exact n9622_0_0j4
  · exact n9622_0_0j5
  · exact n9622_0_0j6
  · exact n9622_0_0j7
  · exact n9622_0_0j8
  · exact n9622_0_0j9
  · exact n9622_0_0j10
private theorem n9623_0_0j0 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t0
private theorem n9623_0_0j1 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t1
private theorem n9623_0_0j2 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t2
private theorem n9623_0_0j3 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t3
private theorem n9623_0_0j5 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t5
private theorem n9623_0_0j6 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9623_0_0v (fun _ => activeSpan135) n9623_0_0t6
private theorem n9623_0_0j7 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t7
private theorem n9623_0_0j8 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t8
private theorem n9623_0_0j9 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9623_0_0v (by simp) n9623_0_0t9
private theorem n9623_0_0j4 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9623_valid endpointValue9624_valid endpointPass9623_4
private theorem n9623_0_0j10 : SpanFeatureComponent (atomOwner ⟨9623,by decide⟩) 135 (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) (⟨278339,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9623_valid endpointValue9624_valid endpointPass9623_10
theorem atomReplay9623 : Numerics.SpanFeatureBounds (atomOwner ⟨9623,by decide⟩) (atomSpan ⟨9623,by decide⟩) (atomLeft ⟨9623,by decide⟩) (atomRight ⟨9623,by decide⟩) := by
  have hs : atomSpan ⟨9623,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9623,by decide⟩ = (⟨30781796401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9623,by decide⟩ = (⟨278339,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9623_0_0j0
  · exact n9623_0_0j1
  · exact n9623_0_0j2
  · exact n9623_0_0j3
  · exact n9623_0_0j4
  · exact n9623_0_0j5
  · exact n9623_0_0j6
  · exact n9623_0_0j7
  · exact n9623_0_0j8
  · exact n9623_0_0j9
  · exact n9623_0_0j10
private theorem n9624_0_0j0 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t0
private theorem n9624_0_0j1 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t1
private theorem n9624_0_0j2 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t2
private theorem n9624_0_0j3 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t3
private theorem n9624_0_0j5 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t5
private theorem n9624_0_0j6 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9624_0_0v (fun _ => activeSpan135) n9624_0_0t6
private theorem n9624_0_0j7 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t7
private theorem n9624_0_0j8 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t8
private theorem n9624_0_0j9 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9624_0_0v (by simp) n9624_0_0t9
private theorem n9624_0_0j4 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9624_valid endpointValue9625_valid endpointPass9624_4
private theorem n9624_0_0j10 : SpanFeatureComponent (atomOwner ⟨9624,by decide⟩) 135 (⟨278339,409600,by decide,by decide⟩ : ℚ) (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9624_valid endpointValue9625_valid endpointPass9624_10
theorem atomReplay9624 : Numerics.SpanFeatureBounds (atomOwner ⟨9624,by decide⟩) (atomSpan ⟨9624,by decide⟩) (atomLeft ⟨9624,by decide⟩) (atomRight ⟨9624,by decide⟩) := by
  have hs : atomSpan ⟨9624,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9624,by decide⟩ = (⟨278339,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9624,by decide⟩ = (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9624_0_0j0
  · exact n9624_0_0j1
  · exact n9624_0_0j2
  · exact n9624_0_0j3
  · exact n9624_0_0j4
  · exact n9624_0_0j5
  · exact n9624_0_0j6
  · exact n9624_0_0j7
  · exact n9624_0_0j8
  · exact n9624_0_0j9
  · exact n9624_0_0j10
private theorem n9625_0_0j0 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t0
private theorem n9625_0_0j1 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t1
private theorem n9625_0_0j2 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t2
private theorem n9625_0_0j3 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t3
private theorem n9625_0_0j5 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t5
private theorem n9625_0_0j6 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9625_0_0v (fun _ => activeSpan135) n9625_0_0t6
private theorem n9625_0_0j7 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t7
private theorem n9625_0_0j8 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t8
private theorem n9625_0_0j9 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9625_0_0v (by simp) n9625_0_0t9
private theorem n9625_0_0j4 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9625_valid endpointValue9626_valid endpointPass9625_4
private theorem n9625_0_0j10 : SpanFeatureComponent (atomOwner ⟨9625,by decide⟩) 135 (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9625_valid endpointValue9626_valid endpointPass9625_10
theorem atomReplay9625 : Numerics.SpanFeatureBounds (atomOwner ⟨9625,by decide⟩) (atomSpan ⟨9625,by decide⟩) (atomLeft ⟨9625,by decide⟩) (atomRight ⟨9625,by decide⟩) := by
  have hs : atomSpan ⟨9625,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9625,by decide⟩ = (⟨6156467107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9625,by decide⟩ = (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9625_0_0j0
  · exact n9625_0_0j1
  · exact n9625_0_0j2
  · exact n9625_0_0j3
  · exact n9625_0_0j4
  · exact n9625_0_0j5
  · exact n9625_0_0j6
  · exact n9625_0_0j7
  · exact n9625_0_0j8
  · exact n9625_0_0j9
  · exact n9625_0_0j10
private theorem n9626_0_0j0 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t0
private theorem n9626_0_0j1 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t1
private theorem n9626_0_0j2 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t2
private theorem n9626_0_0j3 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t3
private theorem n9626_0_0j5 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t5
private theorem n9626_0_0j6 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9626_0_0v (fun _ => activeSpan135) n9626_0_0t6
private theorem n9626_0_0j7 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t7
private theorem n9626_0_0j8 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t8
private theorem n9626_0_0j9 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9626_0_0v (by simp) n9626_0_0t9
private theorem n9626_0_0j4 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9626_valid endpointValue9627_valid endpointPass9626_4
private theorem n9626_0_0j10 : SpanFeatureComponent (atomOwner ⟨9626,by decide⟩) 135 (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) (⟨228021251,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9626_valid endpointValue9627_valid endpointPass9626_10
theorem atomReplay9626 : Numerics.SpanFeatureBounds (atomOwner ⟨9626,by decide⟩) (atomSpan ⟨9626,by decide⟩) (atomLeft ⟨9626,by decide⟩) (atomRight ⟨9626,by decide⟩) := by
  have hs : atomSpan ⟨9626,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9626,by decide⟩ = (⟨3847825367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9626,by decide⟩ = (⟨228021251,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9626_0_0j0
  · exact n9626_0_0j1
  · exact n9626_0_0j2
  · exact n9626_0_0j3
  · exact n9626_0_0j4
  · exact n9626_0_0j5
  · exact n9626_0_0j6
  · exact n9626_0_0j7
  · exact n9626_0_0j8
  · exact n9626_0_0j9
  · exact n9626_0_0j10
private theorem n9627_0_0j0 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t0
private theorem n9627_0_0j1 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t1
private theorem n9627_0_0j2 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t2
private theorem n9627_0_0j3 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t3
private theorem n9627_0_0j5 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t5
private theorem n9627_0_0j6 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9627_0_0v (fun _ => activeSpan135) n9627_0_0t6
private theorem n9627_0_0j7 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t7
private theorem n9627_0_0j8 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t8
private theorem n9627_0_0j9 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9627_0_0v (by simp) n9627_0_0t9
private theorem n9627_0_0j4 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9627_valid endpointValue9628_valid endpointPass9627_4
private theorem n9627_0_0j10 : SpanFeatureComponent (atomOwner ⟨9627,by decide⟩) 135 (⟨228021251,335544320,by decide,by decide⟩ : ℚ) (⟨480986459,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9627_valid endpointValue9628_valid endpointPass9627_10
theorem atomReplay9627 : Numerics.SpanFeatureBounds (atomOwner ⟨9627,by decide⟩) (atomSpan ⟨9627,by decide⟩) (atomLeft ⟨9627,by decide⟩) (atomRight ⟨9627,by decide⟩) := by
  have hs : atomSpan ⟨9627,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9627,by decide⟩ = (⟨228021251,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9627,by decide⟩ = (⟨480986459,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9627_0_0j0
  · exact n9627_0_0j1
  · exact n9627_0_0j2
  · exact n9627_0_0j3
  · exact n9627_0_0j4
  · exact n9627_0_0j5
  · exact n9627_0_0j6
  · exact n9627_0_0j7
  · exact n9627_0_0j8
  · exact n9627_0_0j9
  · exact n9627_0_0j10
private theorem n9628_0_0j0 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t0
private theorem n9628_0_0j1 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t1
private theorem n9628_0_0j2 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t2
private theorem n9628_0_0j3 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t3
private theorem n9628_0_0j5 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t5
private theorem n9628_0_0j6 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9628_0_0v (fun _ => activeSpan135) n9628_0_0t6
private theorem n9628_0_0j7 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t7
private theorem n9628_0_0j8 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t8
private theorem n9628_0_0j9 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9628_0_0v (by simp) n9628_0_0t9
private theorem n9628_0_0j4 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9628_valid endpointValue9629_valid endpointPass9628_4
private theorem n9628_0_0j10 : SpanFeatureComponent (atomOwner ⟨9628,by decide⟩) 135 (⟨480986459,707788800,by decide,by decide⟩ : ℚ) (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9628_valid endpointValue9629_valid endpointPass9628_10
theorem atomReplay9628 : Numerics.SpanFeatureBounds (atomOwner ⟨9628,by decide⟩) (atomSpan ⟨9628,by decide⟩) (atomLeft ⟨9628,by decide⟩) (atomRight ⟨9628,by decide⟩) := by
  have hs : atomSpan ⟨9628,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9628,by decide⟩ = (⟨480986459,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9628,by decide⟩ = (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9628_0_0j0
  · exact n9628_0_0j1
  · exact n9628_0_0j2
  · exact n9628_0_0j3
  · exact n9628_0_0j4
  · exact n9628_0_0j5
  · exact n9628_0_0j6
  · exact n9628_0_0j7
  · exact n9628_0_0j8
  · exact n9628_0_0j9
  · exact n9628_0_0j10
private theorem n9629_0_0j0 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t0
private theorem n9629_0_0j1 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t1
private theorem n9629_0_0j2 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t2
private theorem n9629_0_0j3 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t3
private theorem n9629_0_0j5 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t5
private theorem n9629_0_0j6 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9629_0_0v (fun _ => activeSpan135) n9629_0_0t6
private theorem n9629_0_0j7 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t7
private theorem n9629_0_0j8 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t8
private theorem n9629_0_0j9 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9629_0_0v (by simp) n9629_0_0t9
private theorem n9629_0_0j4 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9629_valid endpointValue9630_valid endpointPass9629_4
private theorem n9629_0_0j10 : SpanFeatureComponent (atomOwner ⟨9629,by decide⟩) 135 (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) (⟨28503387,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9629_valid endpointValue9630_valid endpointPass9629_10
theorem atomReplay9629 : Numerics.SpanFeatureBounds (atomOwner ⟨9629,by decide⟩) (atomSpan ⟨9629,by decide⟩) (atomLeft ⟨9629,by decide⟩) (atomRight ⟨9629,by decide⟩) := by
  have hs : atomSpan ⟨9629,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9629,by decide⟩ = (⟨30783396403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9629,by decide⟩ = (⟨28503387,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9629_0_0j0
  · exact n9629_0_0j1
  · exact n9629_0_0j2
  · exact n9629_0_0j3
  · exact n9629_0_0j4
  · exact n9629_0_0j5
  · exact n9629_0_0j6
  · exact n9629_0_0j7
  · exact n9629_0_0j8
  · exact n9629_0_0j9
  · exact n9629_0_0j10
private theorem n9630_0_0j0 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t0
private theorem n9630_0_0j1 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t1
private theorem n9630_0_0j2 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t2
private theorem n9630_0_0j3 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t3
private theorem n9630_0_0j5 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t5
private theorem n9630_0_0j6 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9630_0_0v (fun _ => activeSpan135) n9630_0_0t6
private theorem n9630_0_0j7 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t7
private theorem n9630_0_0j8 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t8
private theorem n9630_0_0j9 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9630_0_0v (by simp) n9630_0_0t9
private theorem n9630_0_0j4 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9630_valid endpointValue9631_valid endpointPass9630_4
private theorem n9630_0_0j10 : SpanFeatureComponent (atomOwner ⟨9630,by decide⟩) 135 (⟨28503387,41943040,by decide,by decide⟩ : ℚ) (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9630_valid endpointValue9631_valid endpointPass9630_10
theorem atomReplay9630 : Numerics.SpanFeatureBounds (atomOwner ⟨9630,by decide⟩) (atomSpan ⟨9630,by decide⟩) (atomLeft ⟨9630,by decide⟩) (atomRight ⟨9630,by decide⟩) := by
  have hs : atomSpan ⟨9630,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9630,by decide⟩ = (⟨28503387,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9630,by decide⟩ = (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9630_0_0j0
  · exact n9630_0_0j1
  · exact n9630_0_0j2
  · exact n9630_0_0j3
  · exact n9630_0_0j4
  · exact n9630_0_0j5
  · exact n9630_0_0j6
  · exact n9630_0_0j7
  · exact n9630_0_0j8
  · exact n9630_0_0j9
  · exact n9630_0_0j10
private theorem n9631_0_0j0 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t0
private theorem n9631_0_0j1 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t1
private theorem n9631_0_0j2 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t2
private theorem n9631_0_0j3 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t3
private theorem n9631_0_0j5 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t5
private theorem n9631_0_0j6 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9631_0_0v (fun _ => activeSpan135) n9631_0_0t6
private theorem n9631_0_0j7 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t7
private theorem n9631_0_0j8 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t8
private theorem n9631_0_0j9 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9631_0_0v (by simp) n9631_0_0t9
private theorem n9631_0_0j4 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9631_valid endpointValue9632_valid endpointPass9631_4
private theorem n9631_0_0j10 : SpanFeatureComponent (atomOwner ⟨9631,by decide⟩) 135 (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) (⟨12025069,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9631_valid endpointValue9632_valid endpointPass9631_10
theorem atomReplay9631 : Numerics.SpanFeatureBounds (atomOwner ⟨9631,by decide⟩) (atomSpan ⟨9631,by decide⟩) (atomLeft ⟨9631,by decide⟩) (atomRight ⟨9631,by decide⟩) := by
  have hs : atomSpan ⟨9631,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9631,by decide⟩ = (⟨30783918041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9631,by decide⟩ = (⟨12025069,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9631_0_0j0
  · exact n9631_0_0j1
  · exact n9631_0_0j2
  · exact n9631_0_0j3
  · exact n9631_0_0j4
  · exact n9631_0_0j5
  · exact n9631_0_0j6
  · exact n9631_0_0j7
  · exact n9631_0_0j8
  · exact n9631_0_0j9
  · exact n9631_0_0j10

theorem replayPart300 : CoversIndices AtomReplayed 9600 9632 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9600 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9600
  · intro h
    exact atomReplay9601
  · intro h
    exact atomReplay9602
  · intro h
    exact atomReplay9603
  · intro h
    exact atomReplay9604
  · intro h
    exact atomReplay9605
  · intro h
    exact atomReplay9606
  · intro h
    exact atomReplay9607
  · intro h
    exact atomReplay9608
  · intro h
    exact atomReplay9609
  · intro h
    exact atomReplay9610
  · intro h
    exact atomReplay9611
  · intro h
    exact atomReplay9612
  · intro h
    exact atomReplay9613
  · intro h
    exact atomReplay9614
  · intro h
    exact atomReplay9615
  · intro h
    exact atomReplay9616
  · intro h
    exact atomReplay9617
  · intro h
    exact atomReplay9618
  · intro h
    exact atomReplay9619
  · intro h
    exact atomReplay9620
  · intro h
    exact atomReplay9621
  · intro h
    exact atomReplay9622
  · intro h
    exact atomReplay9623
  · intro h
    exact atomReplay9624
  · intro h
    exact atomReplay9625
  · intro h
    exact atomReplay9626
  · intro h
    exact atomReplay9627
  · intro h
    exact atomReplay9628
  · intro h
    exact atomReplay9629
  · intro h
    exact atomReplay9630
  · intro h
    exact atomReplay9631
end Frankl.CertificateFeature
