import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part373
import Frankl.CertificateFeatureReplay.Part371
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11936_0_0j0 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t0
private theorem n11936_0_0j1 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t1
private theorem n11936_0_0j2 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t2
private theorem n11936_0_0j3 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t3
private theorem n11936_0_0j5 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t5
private theorem n11936_0_0j6 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11936_0_0v (fun _ => activeSpan140) n11936_0_0t6
private theorem n11936_0_0j7 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t7
private theorem n11936_0_0j8 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t8
private theorem n11936_0_0j9 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11936_0_0v (by simp) n11936_0_0t9
private theorem n11936_0_0j4 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11936_valid endpointValue11937_valid endpointPass11936_4
private theorem n11936_0_0j10 : SpanFeatureComponent (atomOwner ⟨11936,by decide⟩) 140 (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11936_valid endpointValue11937_valid endpointPass11936_10
theorem atomReplay11936 : Numerics.SpanFeatureBounds (atomOwner ⟨11936,by decide⟩) (atomSpan ⟨11936,by decide⟩) (atomLeft ⟨11936,by decide⟩) (atomRight ⟨11936,by decide⟩) := by
  have hs : atomSpan ⟨11936,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11936,by decide⟩ = (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11936,by decide⟩ = (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11936_0_0j0
  · exact n11936_0_0j1
  · exact n11936_0_0j2
  · exact n11936_0_0j3
  · exact n11936_0_0j4
  · exact n11936_0_0j5
  · exact n11936_0_0j6
  · exact n11936_0_0j7
  · exact n11936_0_0j8
  · exact n11936_0_0j9
  · exact n11936_0_0j10
private theorem n11937_0_0j0 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t0
private theorem n11937_0_0j1 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t1
private theorem n11937_0_0j2 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t2
private theorem n11937_0_0j3 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t3
private theorem n11937_0_0j5 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t5
private theorem n11937_0_0j6 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11937_0_0v (fun _ => activeSpan140) n11937_0_0t6
private theorem n11937_0_0j7 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t7
private theorem n11937_0_0j8 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t8
private theorem n11937_0_0j9 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11937_0_0v (by simp) n11937_0_0t9
private theorem n11937_0_0j4 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11937_valid endpointValue11938_valid endpointPass11937_4
private theorem n11937_0_0j10 : SpanFeatureComponent (atomOwner ⟨11937,by decide⟩) 140 (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) (⟨194141,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11937_valid endpointValue11938_valid endpointPass11937_10
theorem atomReplay11937 : Numerics.SpanFeatureBounds (atomOwner ⟨11937,by decide⟩) (atomSpan ⟨11937,by decide⟩) (atomLeft ⟨11937,by decide⟩) (atomRight ⟨11937,by decide⟩) := by
  have hs : atomSpan ⟨11937,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11937,by decide⟩ = (⟨1178060083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11937,by decide⟩ = (⟨194141,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11937_0_0j0
  · exact n11937_0_0j1
  · exact n11937_0_0j2
  · exact n11937_0_0j3
  · exact n11937_0_0j4
  · exact n11937_0_0j5
  · exact n11937_0_0j6
  · exact n11937_0_0j7
  · exact n11937_0_0j8
  · exact n11937_0_0j9
  · exact n11937_0_0j10
private theorem n11938_0_0j0 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t0
private theorem n11938_0_0j1 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t1
private theorem n11938_0_0j2 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t2
private theorem n11938_0_0j3 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t3
private theorem n11938_0_0j5 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t5
private theorem n11938_0_0j6 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11938_0_0v (fun _ => activeSpan140) n11938_0_0t6
private theorem n11938_0_0j7 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t7
private theorem n11938_0_0j8 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t8
private theorem n11938_0_0j9 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11938_0_0v (by simp) n11938_0_0t9
private theorem n11938_0_0j4 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11938_valid endpointValue11939_valid endpointPass11938_4
private theorem n11938_0_0j10 : SpanFeatureComponent (atomOwner ⟨11938,by decide⟩) 140 (⟨194141,276480,by decide,by decide⟩ : ℚ) (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11938_valid endpointValue11939_valid endpointPass11938_10
theorem atomReplay11938 : Numerics.SpanFeatureBounds (atomOwner ⟨11938,by decide⟩) (atomSpan ⟨11938,by decide⟩) (atomLeft ⟨11938,by decide⟩) (atomRight ⟨11938,by decide⟩) := by
  have hs : atomSpan ⟨11938,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11938,by decide⟩ = (⟨194141,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11938,by decide⟩ = (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11938_0_0j0
  · exact n11938_0_0j1
  · exact n11938_0_0j2
  · exact n11938_0_0j3
  · exact n11938_0_0j4
  · exact n11938_0_0j5
  · exact n11938_0_0j6
  · exact n11938_0_0j7
  · exact n11938_0_0j8
  · exact n11938_0_0j9
  · exact n11938_0_0j10
private theorem n11939_0_0j0 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t0
private theorem n11939_0_0j1 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t1
private theorem n11939_0_0j2 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t2
private theorem n11939_0_0j3 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t3
private theorem n11939_0_0j5 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t5
private theorem n11939_0_0j6 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11939_0_0v (fun _ => activeSpan140) n11939_0_0t6
private theorem n11939_0_0j7 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t7
private theorem n11939_0_0j8 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t8
private theorem n11939_0_0j9 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11939_0_0v (by simp) n11939_0_0t9
private theorem n11939_0_0j4 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11939_valid endpointValue11940_valid endpointPass11939_4
private theorem n11939_0_0j10 : SpanFeatureComponent (atomOwner ⟨11939,by decide⟩) 140 (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) (⟨147263613,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11939_valid endpointValue11940_valid endpointPass11939_10
theorem atomReplay11939 : Numerics.SpanFeatureBounds (atomOwner ⟨11939,by decide⟩) (atomSpan ⟨11939,by decide⟩) (atomLeft ⟨11939,by decide⟩) (atomRight ⟨11939,by decide⟩) := by
  have hs : atomSpan ⟨11939,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11939,by decide⟩ = (⟨31808500831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11939,by decide⟩ = (⟨147263613,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11939_0_0j0
  · exact n11939_0_0j1
  · exact n11939_0_0j2
  · exact n11939_0_0j3
  · exact n11939_0_0j4
  · exact n11939_0_0j5
  · exact n11939_0_0j6
  · exact n11939_0_0j7
  · exact n11939_0_0j8
  · exact n11939_0_0j9
  · exact n11939_0_0j10
private theorem n11940_0_0j0 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t0
private theorem n11940_0_0j1 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t1
private theorem n11940_0_0j2 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t2
private theorem n11940_0_0j3 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t3
private theorem n11940_0_0j5 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t5
private theorem n11940_0_0j6 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11940_0_0v (fun _ => activeSpan140) n11940_0_0t6
private theorem n11940_0_0j7 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t7
private theorem n11940_0_0j8 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t8
private theorem n11940_0_0j9 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11940_0_0v (by simp) n11940_0_0t9
private theorem n11940_0_0j4 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11940_valid endpointValue11941_valid endpointPass11940_4
private theorem n11940_0_0j10 : SpanFeatureComponent (atomOwner ⟨11940,by decide⟩) 140 (⟨147263613,209715200,by decide,by decide⟩ : ℚ) (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11940_valid endpointValue11941_valid endpointPass11940_10
theorem atomReplay11940 : Numerics.SpanFeatureBounds (atomOwner ⟨11940,by decide⟩) (atomSpan ⟨11940,by decide⟩) (atomLeft ⟨11940,by decide⟩) (atomRight ⟨11940,by decide⟩) := by
  have hs : atomSpan ⟨11940,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11940,by decide⟩ = (⟨147263613,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11940,by decide⟩ = (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11940_0_0j0
  · exact n11940_0_0j1
  · exact n11940_0_0j2
  · exact n11940_0_0j3
  · exact n11940_0_0j4
  · exact n11940_0_0j5
  · exact n11940_0_0j6
  · exact n11940_0_0j7
  · exact n11940_0_0j8
  · exact n11940_0_0j9
  · exact n11940_0_0j10
private theorem n11941_0_0j0 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t0
private theorem n11941_0_0j1 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t1
private theorem n11941_0_0j2 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t2
private theorem n11941_0_0j3 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t3
private theorem n11941_0_0j5 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t5
private theorem n11941_0_0j6 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11941_0_0v (fun _ => activeSpan140) n11941_0_0t6
private theorem n11941_0_0j7 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t7
private theorem n11941_0_0j8 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t8
private theorem n11941_0_0j9 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11941_0_0v (by simp) n11941_0_0t9
private theorem n11941_0_0j4 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11941_valid endpointValue11942_valid endpointPass11941_4
private theorem n11941_0_0j10 : SpanFeatureComponent (atomOwner ⟨11941,by decide⟩) 140 (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) (⟨497028439,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11941_valid endpointValue11942_valid endpointPass11941_10
theorem atomReplay11941 : Numerics.SpanFeatureBounds (atomOwner ⟨11941,by decide⟩) (atomSpan ⟨11941,by decide⟩) (atomLeft ⟨11941,by decide⟩) (atomRight ⟨11941,by decide⟩) := by
  have hs : atomSpan ⟨11941,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11941,by decide⟩ = (⟨6361876033,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11941,by decide⟩ = (⟨497028439,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11941_0_0j0
  · exact n11941_0_0j1
  · exact n11941_0_0j2
  · exact n11941_0_0j3
  · exact n11941_0_0j4
  · exact n11941_0_0j5
  · exact n11941_0_0j6
  · exact n11941_0_0j7
  · exact n11941_0_0j8
  · exact n11941_0_0j9
  · exact n11941_0_0j10
private theorem n11942_0_0j0 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t0
private theorem n11942_0_0j1 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t1
private theorem n11942_0_0j2 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t2
private theorem n11942_0_0j3 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t3
private theorem n11942_0_0j5 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t5
private theorem n11942_0_0j6 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11942_0_0v (fun _ => activeSpan140) n11942_0_0t6
private theorem n11942_0_0j7 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t7
private theorem n11942_0_0j8 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t8
private theorem n11942_0_0j9 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11942_0_0v (by simp) n11942_0_0t9
private theorem n11942_0_0j4 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11942_valid endpointValue11943_valid endpointPass11942_4
private theorem n11942_0_0j10 : SpanFeatureComponent (atomOwner ⟨11942,by decide⟩) 140 (⟨497028439,707788800,by decide,by decide⟩ : ℚ) (⟨235631557,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11942_valid endpointValue11943_valid endpointPass11942_10
theorem atomReplay11942 : Numerics.SpanFeatureBounds (atomOwner ⟨11942,by decide⟩) (atomSpan ⟨11942,by decide⟩) (atomLeft ⟨11942,by decide⟩) (atomRight ⟨11942,by decide⟩) := by
  have hs : atomSpan ⟨11942,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11942,by decide⟩ = (⟨497028439,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11942,by decide⟩ = (⟨235631557,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11942_0_0j0
  · exact n11942_0_0j1
  · exact n11942_0_0j2
  · exact n11942_0_0j3
  · exact n11942_0_0j4
  · exact n11942_0_0j5
  · exact n11942_0_0j6
  · exact n11942_0_0j7
  · exact n11942_0_0j8
  · exact n11942_0_0j9
  · exact n11942_0_0j10
private theorem n11943_0_0j0 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t0
private theorem n11943_0_0j1 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t1
private theorem n11943_0_0j2 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t2
private theorem n11943_0_0j3 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t3
private theorem n11943_0_0j5 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t5
private theorem n11943_0_0j6 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11943_0_0v (fun _ => activeSpan140) n11943_0_0t6
private theorem n11943_0_0j7 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t7
private theorem n11943_0_0j8 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t8
private theorem n11943_0_0j9 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11943_0_0v (by simp) n11943_0_0t9
private theorem n11943_0_0j4 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11943_valid endpointValue11944_valid endpointPass11943_4
private theorem n11943_0_0j10 : SpanFeatureComponent (atomOwner ⟨11943,by decide⟩) 140 (⟨235631557,335544320,by decide,by decide⟩ : ℚ) (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11943_valid endpointValue11944_valid endpointPass11943_10
theorem atomReplay11943 : Numerics.SpanFeatureBounds (atomOwner ⟨11943,by decide⟩) (atomSpan ⟨11943,by decide⟩) (atomLeft ⟨11943,by decide⟩) (atomRight ⟨11943,by decide⟩) := by
  have hs : atomSpan ⟨11943,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11943,by decide⟩ = (⟨235631557,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11943,by decide⟩ = (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11943_0_0j0
  · exact n11943_0_0j1
  · exact n11943_0_0j2
  · exact n11943_0_0j3
  · exact n11943_0_0j4
  · exact n11943_0_0j5
  · exact n11943_0_0j6
  · exact n11943_0_0j7
  · exact n11943_0_0j8
  · exact n11943_0_0j9
  · exact n11943_0_0j10
private theorem n11944_0_0j0 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t0
private theorem n11944_0_0j1 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t1
private theorem n11944_0_0j2 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t2
private theorem n11944_0_0j3 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t3
private theorem n11944_0_0j5 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t5
private theorem n11944_0_0j6 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11944_0_0v (fun _ => activeSpan140) n11944_0_0t6
private theorem n11944_0_0j7 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t7
private theorem n11944_0_0j8 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t8
private theorem n11944_0_0j9 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11944_0_0v (by simp) n11944_0_0t9
private theorem n11944_0_0j4 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11944_valid endpointValue11945_valid endpointPass11944_4
private theorem n11944_0_0j10 : SpanFeatureComponent (atomOwner ⟨11944,by decide⟩) 140 (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11944_valid endpointValue11945_valid endpointPass11944_10
theorem atomReplay11944 : Numerics.SpanFeatureBounds (atomOwner ⟨11944,by decide⟩) (atomSpan ⟨11944,by decide⟩) (atomLeft ⟨11944,by decide⟩) (atomRight ⟨11944,by decide⟩) := by
  have hs : atomSpan ⟨11944,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11944,by decide⟩ = (⟨3976337557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11944,by decide⟩ = (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11944_0_0j0
  · exact n11944_0_0j1
  · exact n11944_0_0j2
  · exact n11944_0_0j3
  · exact n11944_0_0j4
  · exact n11944_0_0j5
  · exact n11944_0_0j6
  · exact n11944_0_0j7
  · exact n11944_0_0j8
  · exact n11944_0_0j9
  · exact n11944_0_0j10
private theorem n11945_0_0j0 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t0
private theorem n11945_0_0j1 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t1
private theorem n11945_0_0j2 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t2
private theorem n11945_0_0j3 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t3
private theorem n11945_0_0j5 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t5
private theorem n11945_0_0j6 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11945_0_0v (fun _ => activeSpan140) n11945_0_0t6
private theorem n11945_0_0j7 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t7
private theorem n11945_0_0j8 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t8
private theorem n11945_0_0j9 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11945_0_0v (by simp) n11945_0_0t9
private theorem n11945_0_0j4 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11945_valid endpointValue11946_valid endpointPass11945_4
private theorem n11945_0_0j10 : SpanFeatureComponent (atomOwner ⟨11945,by decide⟩) 140 (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) (⟨460237,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11945_valid endpointValue11946_valid endpointPass11945_10
theorem atomReplay11945 : Numerics.SpanFeatureBounds (atomOwner ⟨11945,by decide⟩) (atomSpan ⟨11945,by decide⟩) (atomLeft ⟨11945,by decide⟩) (atomRight ⟨11945,by decide⟩) := by
  have hs : atomSpan ⟨11945,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11945,by decide⟩ = (⟨31811140873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11945,by decide⟩ = (⟨460237,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11945_0_0j0
  · exact n11945_0_0j1
  · exact n11945_0_0j2
  · exact n11945_0_0j3
  · exact n11945_0_0j4
  · exact n11945_0_0j5
  · exact n11945_0_0j6
  · exact n11945_0_0j7
  · exact n11945_0_0j8
  · exact n11945_0_0j9
  · exact n11945_0_0j10
private theorem n11946_0_0j0 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t0
private theorem n11946_0_0j1 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t1
private theorem n11946_0_0j2 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t2
private theorem n11946_0_0j3 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t3
private theorem n11946_0_0j5 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t5
private theorem n11946_0_0j6 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11946_0_0v (fun _ => activeSpan140) n11946_0_0t6
private theorem n11946_0_0j7 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t7
private theorem n11946_0_0j8 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t8
private theorem n11946_0_0j9 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11946_0_0v (by simp) n11946_0_0t9
private theorem n11946_0_0j4 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11946_valid endpointValue11947_valid endpointPass11946_4
private theorem n11946_0_0j10 : SpanFeatureComponent (atomOwner ⟨11946,by decide⟩) 140 (⟨460237,655360,by decide,by decide⟩ : ℚ) (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11946_valid endpointValue11947_valid endpointPass11946_10
theorem atomReplay11946 : Numerics.SpanFeatureBounds (atomOwner ⟨11946,by decide⟩) (atomSpan ⟨11946,by decide⟩) (atomLeft ⟨11946,by decide⟩) (atomRight ⟨11946,by decide⟩) := by
  have hs : atomSpan ⟨11946,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11946,by decide⟩ = (⟨460237,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11946,by decide⟩ = (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11946_0_0j0
  · exact n11946_0_0j1
  · exact n11946_0_0j2
  · exact n11946_0_0j3
  · exact n11946_0_0j4
  · exact n11946_0_0j5
  · exact n11946_0_0j6
  · exact n11946_0_0j7
  · exact n11946_0_0j8
  · exact n11946_0_0j9
  · exact n11946_0_0j10
private theorem n11947_0_0j0 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t0
private theorem n11947_0_0j1 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t1
private theorem n11947_0_0j2 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t2
private theorem n11947_0_0j3 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t3
private theorem n11947_0_0j5 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t5
private theorem n11947_0_0j6 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11947_0_0v (fun _ => activeSpan140) n11947_0_0t6
private theorem n11947_0_0j7 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t7
private theorem n11947_0_0j8 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t8
private theorem n11947_0_0j9 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11947_0_0v (by simp) n11947_0_0t9
private theorem n11947_0_0j4 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11947_valid endpointValue11948_valid endpointPass11947_4
private theorem n11947_0_0j10 : SpanFeatureComponent (atomOwner ⟨11947,by decide⟩) 140 (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) (⟨159062315,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11947_valid endpointValue11948_valid endpointPass11947_10
theorem atomReplay11947 : Numerics.SpanFeatureBounds (atomOwner ⟨11947,by decide⟩) (atomSpan ⟨11947,by decide⟩) (atomLeft ⟨11947,by decide⟩) (atomRight ⟨11947,by decide⟩) := by
  have hs : atomSpan ⟨11947,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11947,by decide⟩ = (⟨31812022151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11947,by decide⟩ = (⟨159062315,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11947_0_0j0
  · exact n11947_0_0j1
  · exact n11947_0_0j2
  · exact n11947_0_0j3
  · exact n11947_0_0j4
  · exact n11947_0_0j5
  · exact n11947_0_0j6
  · exact n11947_0_0j7
  · exact n11947_0_0j8
  · exact n11947_0_0j9
  · exact n11947_0_0j10
private theorem n11948_0_0j0 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t0
private theorem n11948_0_0j1 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t1
private theorem n11948_0_0j2 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t2
private theorem n11948_0_0j3 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t3
private theorem n11948_0_0j5 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t5
private theorem n11948_0_0j6 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11948_0_0v (fun _ => activeSpan140) n11948_0_0t6
private theorem n11948_0_0j7 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t7
private theorem n11948_0_0j8 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t8
private theorem n11948_0_0j9 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11948_0_0v (by simp) n11948_0_0t9
private theorem n11948_0_0j4 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11948_valid endpointValue11949_valid endpointPass11948_4
private theorem n11948_0_0j10 : SpanFeatureComponent (atomOwner ⟨11948,by decide⟩) 140 (⟨159062315,226492416,by decide,by decide⟩ : ℚ) (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11948_valid endpointValue11949_valid endpointPass11948_10
theorem atomReplay11948 : Numerics.SpanFeatureBounds (atomOwner ⟨11948,by decide⟩) (atomSpan ⟨11948,by decide⟩) (atomLeft ⟨11948,by decide⟩) (atomRight ⟨11948,by decide⟩) := by
  have hs : atomSpan ⟨11948,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11948,by decide⟩ = (⟨159062315,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11948,by decide⟩ = (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11948_0_0j0
  · exact n11948_0_0j1
  · exact n11948_0_0j2
  · exact n11948_0_0j3
  · exact n11948_0_0j4
  · exact n11948_0_0j5
  · exact n11948_0_0j6
  · exact n11948_0_0j7
  · exact n11948_0_0j8
  · exact n11948_0_0j9
  · exact n11948_0_0j10
private theorem n11949_0_0j0 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t0
private theorem n11949_0_0j1 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t1
private theorem n11949_0_0j2 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t2
private theorem n11949_0_0j3 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t3
private theorem n11949_0_0j5 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t5
private theorem n11949_0_0j6 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11949_0_0v (fun _ => activeSpan140) n11949_0_0t6
private theorem n11949_0_0j7 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t7
private theorem n11949_0_0j8 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t8
private theorem n11949_0_0j9 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11949_0_0v (by simp) n11949_0_0t9
private theorem n11949_0_0j4 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11949_valid endpointValue11950_valid endpointPass11949_4
private theorem n11949_0_0j10 : SpanFeatureComponent (atomOwner ⟨11949,by decide⟩) 140 (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) (⟨497083517,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11949_valid endpointValue11950_valid endpointPass11949_10
theorem atomReplay11949 : Numerics.SpanFeatureBounds (atomOwner ⟨11949,by decide⟩) (atomSpan ⟨11949,by decide⟩) (atomLeft ⟨11949,by decide⟩) (atomRight ⟨11949,by decide⟩) := by
  have hs : atomSpan ⟨11949,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11949,by decide⟩ = (⟨1178255703,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11949,by decide⟩ = (⟨497083517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11949_0_0j0
  · exact n11949_0_0j1
  · exact n11949_0_0j2
  · exact n11949_0_0j3
  · exact n11949_0_0j4
  · exact n11949_0_0j5
  · exact n11949_0_0j6
  · exact n11949_0_0j7
  · exact n11949_0_0j8
  · exact n11949_0_0j9
  · exact n11949_0_0j10
private theorem n11950_0_0j0 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t0
private theorem n11950_0_0j1 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t1
private theorem n11950_0_0j2 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t2
private theorem n11950_0_0j3 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t3
private theorem n11950_0_0j5 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t5
private theorem n11950_0_0j6 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11950_0_0v (fun _ => activeSpan140) n11950_0_0t6
private theorem n11950_0_0j7 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t7
private theorem n11950_0_0j8 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t8
private theorem n11950_0_0j9 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11950_0_0v (by simp) n11950_0_0t9
private theorem n11950_0_0j4 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11950_valid endpointValue11951_valid endpointPass11950_4
private theorem n11950_0_0j10 : SpanFeatureComponent (atomOwner ⟨11950,by decide⟩) 140 (⟨497083517,707788800,by decide,by decide⟩ : ℚ) (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11950_valid endpointValue11951_valid endpointPass11950_10
theorem atomReplay11950 : Numerics.SpanFeatureBounds (atomOwner ⟨11950,by decide⟩) (atomSpan ⟨11950,by decide⟩) (atomLeft ⟨11950,by decide⟩) (atomRight ⟨11950,by decide⟩) := by
  have hs : atomSpan ⟨11950,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11950,by decide⟩ = (⟨497083517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11950,by decide⟩ = (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11950_0_0j0
  · exact n11950_0_0j1
  · exact n11950_0_0j2
  · exact n11950_0_0j3
  · exact n11950_0_0j4
  · exact n11950_0_0j5
  · exact n11950_0_0j6
  · exact n11950_0_0j7
  · exact n11950_0_0j8
  · exact n11950_0_0j9
  · exact n11950_0_0j10
private theorem n11951_0_0j0 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t0
private theorem n11951_0_0j1 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t1
private theorem n11951_0_0j2 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t2
private theorem n11951_0_0j3 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t3
private theorem n11951_0_0j5 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t5
private theorem n11951_0_0j6 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11951_0_0v (fun _ => activeSpan140) n11951_0_0t6
private theorem n11951_0_0j7 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t7
private theorem n11951_0_0j8 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t8
private theorem n11951_0_0j9 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11951_0_0v (by simp) n11951_0_0t9
private theorem n11951_0_0j4 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11951_valid endpointValue11952_valid endpointPass11951_4
private theorem n11951_0_0j10 : SpanFeatureComponent (atomOwner ⟨11951,by decide⟩) 140 (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) (⟨147288091,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11951_valid endpointValue11952_valid endpointPass11951_10
theorem atomReplay11951 : Numerics.SpanFeatureBounds (atomOwner ⟨11951,by decide⟩) (atomSpan ⟨11951,by decide⟩) (atomLeft ⟨11951,by decide⟩) (atomRight ⟨11951,by decide⟩) := by
  have hs : atomSpan ⟨11951,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11951,by decide⟩ = (⟨6362757263,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11951,by decide⟩ = (⟨147288091,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11951_0_0j0
  · exact n11951_0_0j1
  · exact n11951_0_0j2
  · exact n11951_0_0j3
  · exact n11951_0_0j4
  · exact n11951_0_0j5
  · exact n11951_0_0j6
  · exact n11951_0_0j7
  · exact n11951_0_0j8
  · exact n11951_0_0j9
  · exact n11951_0_0j10
private theorem n11952_0_0j0 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t0
private theorem n11952_0_0j1 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t1
private theorem n11952_0_0j2 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t2
private theorem n11952_0_0j3 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t3
private theorem n11952_0_0j5 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t5
private theorem n11952_0_0j6 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11952_0_0v (fun _ => activeSpan140) n11952_0_0t6
private theorem n11952_0_0j7 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t7
private theorem n11952_0_0j8 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t8
private theorem n11952_0_0j9 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11952_0_0v (by simp) n11952_0_0t9
private theorem n11952_0_0j4 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11952_valid endpointValue11953_valid endpointPass11952_4
private theorem n11952_0_0j10 : SpanFeatureComponent (atomOwner ⟨11952,by decide⟩) 140 (⟨147288091,209715200,by decide,by decide⟩ : ℚ) (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11952_valid endpointValue11953_valid endpointPass11952_10
theorem atomReplay11952 : Numerics.SpanFeatureBounds (atomOwner ⟨11952,by decide⟩) (atomSpan ⟨11952,by decide⟩) (atomLeft ⟨11952,by decide⟩) (atomRight ⟨11952,by decide⟩) := by
  have hs : atomSpan ⟨11952,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11952,by decide⟩ = (⟨147288091,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11952,by decide⟩ = (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11952_0_0j0
  · exact n11952_0_0j1
  · exact n11952_0_0j2
  · exact n11952_0_0j3
  · exact n11952_0_0j4
  · exact n11952_0_0j5
  · exact n11952_0_0j6
  · exact n11952_0_0j7
  · exact n11952_0_0j8
  · exact n11952_0_0j9
  · exact n11952_0_0j10
private theorem n11953_0_0j0 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t0
private theorem n11953_0_0j1 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t1
private theorem n11953_0_0j2 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t2
private theorem n11953_0_0j3 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t3
private theorem n11953_0_0j5 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t5
private theorem n11953_0_0j6 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11953_0_0v (fun _ => activeSpan140) n11953_0_0t6
private theorem n11953_0_0j7 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t7
private theorem n11953_0_0j8 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t8
private theorem n11953_0_0j9 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11953_0_0v (by simp) n11953_0_0t9
private theorem n11953_0_0j4 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11953_valid endpointValue11954_valid endpointPass11953_4
private theorem n11953_0_0j10 : SpanFeatureComponent (atomOwner ⟨11953,by decide⟩) 140 (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) (⟨7767361,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11953_valid endpointValue11954_valid endpointPass11953_10
theorem atomReplay11953 : Numerics.SpanFeatureBounds (atomOwner ⟨11953,by decide⟩) (atomSpan ⟨11953,by decide⟩) (atomLeft ⟨11953,by decide⟩) (atomRight ⟨11953,by decide⟩) := by
  have hs : atomSpan ⟨11953,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11953,by decide⟩ = (⟨6362933821,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11953,by decide⟩ = (⟨7767361,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11953_0_0j0
  · exact n11953_0_0j1
  · exact n11953_0_0j2
  · exact n11953_0_0j3
  · exact n11953_0_0j4
  · exact n11953_0_0j5
  · exact n11953_0_0j6
  · exact n11953_0_0j7
  · exact n11953_0_0j8
  · exact n11953_0_0j9
  · exact n11953_0_0j10
private theorem n11954_0_0j0 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t0
private theorem n11954_0_0j1 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t1
private theorem n11954_0_0j2 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t2
private theorem n11954_0_0j3 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t3
private theorem n11954_0_0j5 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t5
private theorem n11954_0_0j6 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11954_0_0v (fun _ => activeSpan140) n11954_0_0t6
private theorem n11954_0_0j7 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t7
private theorem n11954_0_0j8 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t8
private theorem n11954_0_0j9 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11954_0_0v (by simp) n11954_0_0t9
private theorem n11954_0_0j4 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11954_valid endpointValue11955_valid endpointPass11954_4
private theorem n11954_0_0j10 : SpanFeatureComponent (atomOwner ⟨11954,by decide⟩) 140 (⟨7767361,11059200,by decide,by decide⟩ : ℚ) (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11954_valid endpointValue11955_valid endpointPass11954_10
theorem atomReplay11954 : Numerics.SpanFeatureBounds (atomOwner ⟨11954,by decide⟩) (atomSpan ⟨11954,by decide⟩) (atomLeft ⟨11954,by decide⟩) (atomRight ⟨11954,by decide⟩) := by
  have hs : atomSpan ⟨11954,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11954,by decide⟩ = (⟨7767361,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11954,by decide⟩ = (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11954_0_0j0
  · exact n11954_0_0j1
  · exact n11954_0_0j2
  · exact n11954_0_0j3
  · exact n11954_0_0j4
  · exact n11954_0_0j5
  · exact n11954_0_0j6
  · exact n11954_0_0j7
  · exact n11954_0_0j8
  · exact n11954_0_0j9
  · exact n11954_0_0j10
private theorem n11955_0_0j0 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t0
private theorem n11955_0_0j1 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t1
private theorem n11955_0_0j2 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t2
private theorem n11955_0_0j3 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t3
private theorem n11955_0_0j5 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t5
private theorem n11955_0_0j6 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11955_0_0v (fun _ => activeSpan140) n11955_0_0t6
private theorem n11955_0_0j7 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t7
private theorem n11955_0_0j8 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t8
private theorem n11955_0_0j9 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11955_0_0v (by simp) n11955_0_0t9
private theorem n11955_0_0j4 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11955_valid endpointValue11956_valid endpointPass11955_4
private theorem n11955_0_0j10 : SpanFeatureComponent (atomOwner ⟨11955,by decide⟩) 140 (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11955_valid endpointValue11956_valid endpointPass11955_10
theorem atomReplay11955 : Numerics.SpanFeatureBounds (atomOwner ⟨11955,by decide⟩) (atomSpan ⟨11955,by decide⟩) (atomLeft ⟨11955,by decide⟩) (atomRight ⟨11955,by decide⟩) := by
  have hs : atomSpan ⟨11955,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11955,by decide⟩ = (⟨1178353789,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11955,by decide⟩ = (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11955_0_0j0
  · exact n11955_0_0j1
  · exact n11955_0_0j2
  · exact n11955_0_0j3
  · exact n11955_0_0j4
  · exact n11955_0_0j5
  · exact n11955_0_0j6
  · exact n11955_0_0j7
  · exact n11955_0_0j8
  · exact n11955_0_0j9
  · exact n11955_0_0j10
private theorem n11956_0_0j0 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t0
private theorem n11956_0_0j1 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t1
private theorem n11956_0_0j2 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t2
private theorem n11956_0_0j3 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t3
private theorem n11956_0_0j5 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t5
private theorem n11956_0_0j6 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11956_0_0v (fun _ => activeSpan140) n11956_0_0t6
private theorem n11956_0_0j7 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t7
private theorem n11956_0_0j8 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t8
private theorem n11956_0_0j9 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11956_0_0v (by simp) n11956_0_0t9
private theorem n11956_0_0j4 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11956_valid endpointValue11957_valid endpointPass11956_4
private theorem n11956_0_0j10 : SpanFeatureComponent (atomOwner ⟨11956,by decide⟩) 140 (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11956_valid endpointValue11957_valid endpointPass11956_10
theorem atomReplay11956 : Numerics.SpanFeatureBounds (atomOwner ⟨11956,by decide⟩) (atomSpan ⟨11956,by decide⟩) (atomLeft ⟨11956,by decide⟩) (atomRight ⟨11956,by decide⟩) := by
  have hs : atomSpan ⟨11956,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11956,by decide⟩ = (⟨795399851,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11956,by decide⟩ = (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11956_0_0j0
  · exact n11956_0_0j1
  · exact n11956_0_0j2
  · exact n11956_0_0j3
  · exact n11956_0_0j4
  · exact n11956_0_0j5
  · exact n11956_0_0j6
  · exact n11956_0_0j7
  · exact n11956_0_0j8
  · exact n11956_0_0j9
  · exact n11956_0_0j10
private theorem n11957_0_0j0 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t0
private theorem n11957_0_0j1 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t1
private theorem n11957_0_0j2 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t2
private theorem n11957_0_0j3 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t3
private theorem n11957_0_0j5 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t5
private theorem n11957_0_0j6 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11957_0_0v (fun _ => activeSpan140) n11957_0_0t6
private theorem n11957_0_0j7 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t7
private theorem n11957_0_0j8 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t8
private theorem n11957_0_0j9 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11957_0_0v (by simp) n11957_0_0t9
private theorem n11957_0_0j4 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11957_valid endpointValue11958_valid endpointPass11957_4
private theorem n11957_0_0j10 : SpanFeatureComponent (atomOwner ⟨11957,by decide⟩) 140 (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) (⟨3682509,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11957_valid endpointValue11958_valid endpointPass11957_10
theorem atomReplay11957 : Numerics.SpanFeatureBounds (atomOwner ⟨11957,by decide⟩) (atomSpan ⟨11957,by decide⟩) (atomLeft ⟨11957,by decide⟩) (atomRight ⟨11957,by decide⟩) := by
  have hs : atomSpan ⟨11957,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11957,by decide⟩ = (⟨31816435861,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11957,by decide⟩ = (⟨3682509,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11957_0_0j0
  · exact n11957_0_0j1
  · exact n11957_0_0j2
  · exact n11957_0_0j3
  · exact n11957_0_0j4
  · exact n11957_0_0j5
  · exact n11957_0_0j6
  · exact n11957_0_0j7
  · exact n11957_0_0j8
  · exact n11957_0_0j9
  · exact n11957_0_0j10
private theorem n11958_0_0j0 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t0
private theorem n11958_0_0j1 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t1
private theorem n11958_0_0j2 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t2
private theorem n11958_0_0j3 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t3
private theorem n11958_0_0j5 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t5
private theorem n11958_0_0j6 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11958_0_0v (fun _ => activeSpan140) n11958_0_0t6
private theorem n11958_0_0j7 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t7
private theorem n11958_0_0j8 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t8
private theorem n11958_0_0j9 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11958_0_0v (by simp) n11958_0_0t9
private theorem n11958_0_0j4 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11958_valid endpointValue11959_valid endpointPass11958_4
private theorem n11958_0_0j10 : SpanFeatureComponent (atomOwner ⟨11958,by decide⟩) 140 (⟨3682509,5242880,by decide,by decide⟩ : ℚ) (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11958_valid endpointValue11959_valid endpointPass11958_10
theorem atomReplay11958 : Numerics.SpanFeatureBounds (atomOwner ⟨11958,by decide⟩) (atomSpan ⟨11958,by decide⟩) (atomLeft ⟨11958,by decide⟩) (atomRight ⟨11958,by decide⟩) := by
  have hs : atomSpan ⟨11958,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11958,by decide⟩ = (⟨3682509,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11958,by decide⟩ = (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11958_0_0j0
  · exact n11958_0_0j1
  · exact n11958_0_0j2
  · exact n11958_0_0j3
  · exact n11958_0_0j4
  · exact n11958_0_0j5
  · exact n11958_0_0j6
  · exact n11958_0_0j7
  · exact n11958_0_0j8
  · exact n11958_0_0j9
  · exact n11958_0_0j10
private theorem n11959_0_0j0 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t0
private theorem n11959_0_0j1 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t1
private theorem n11959_0_0j2 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t2
private theorem n11959_0_0j3 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t3
private theorem n11959_0_0j5 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t5
private theorem n11959_0_0j6 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11959_0_0v (fun _ => activeSpan140) n11959_0_0t6
private theorem n11959_0_0j7 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t7
private theorem n11959_0_0j8 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t8
private theorem n11959_0_0j9 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11959_0_0v (by simp) n11959_0_0t9
private theorem n11959_0_0j4 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11959_valid endpointValue11960_valid endpointPass11959_4
private theorem n11959_0_0j10 : SpanFeatureComponent (atomOwner ⟨11959,by decide⟩) 140 (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11959_valid endpointValue11960_valid endpointPass11959_10
theorem atomReplay11959 : Numerics.SpanFeatureBounds (atomOwner ⟨11959,by decide⟩) (atomSpan ⟨11959,by decide⟩) (atomLeft ⟨11959,by decide⟩) (atomRight ⟨11959,by decide⟩) := by
  have hs : atomSpan ⟨11959,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11959,by decide⟩ = (⟨31817319731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11959,by decide⟩ = (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11959_0_0j0
  · exact n11959_0_0j1
  · exact n11959_0_0j2
  · exact n11959_0_0j3
  · exact n11959_0_0j4
  · exact n11959_0_0j5
  · exact n11959_0_0j6
  · exact n11959_0_0j7
  · exact n11959_0_0j8
  · exact n11959_0_0j9
  · exact n11959_0_0j10
private theorem n11960_0_0j0 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t0
private theorem n11960_0_0j1 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t1
private theorem n11960_0_0j2 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t2
private theorem n11960_0_0j3 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t3
private theorem n11960_0_0j5 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t5
private theorem n11960_0_0j6 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11960_0_0v (fun _ => activeSpan140) n11960_0_0t6
private theorem n11960_0_0j7 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t7
private theorem n11960_0_0j8 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t8
private theorem n11960_0_0j9 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11960_0_0v (by simp) n11960_0_0t9
private theorem n11960_0_0j4 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11960_valid endpointValue11961_valid endpointPass11960_4
private theorem n11960_0_0j10 : SpanFeatureComponent (atomOwner ⟨11960,by decide⟩) 140 (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) (⟨235690399,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11960_valid endpointValue11961_valid endpointPass11960_10
theorem atomReplay11960 : Numerics.SpanFeatureBounds (atomOwner ⟨11960,by decide⟩) (atomSpan ⟨11960,by decide⟩) (atomLeft ⟨11960,by decide⟩) (atomRight ⟨11960,by decide⟩) := by
  have hs : atomSpan ⟨11960,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11960,by decide⟩ = (⟨3977220221,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11960,by decide⟩ = (⟨235690399,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11960_0_0j0
  · exact n11960_0_0j1
  · exact n11960_0_0j2
  · exact n11960_0_0j3
  · exact n11960_0_0j4
  · exact n11960_0_0j5
  · exact n11960_0_0j6
  · exact n11960_0_0j7
  · exact n11960_0_0j8
  · exact n11960_0_0j9
  · exact n11960_0_0j10
private theorem n11961_0_0j0 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t0
private theorem n11961_0_0j1 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t1
private theorem n11961_0_0j2 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t2
private theorem n11961_0_0j3 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t3
private theorem n11961_0_0j5 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t5
private theorem n11961_0_0j6 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11961_0_0v (fun _ => activeSpan140) n11961_0_0t6
private theorem n11961_0_0j7 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t7
private theorem n11961_0_0j8 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t8
private theorem n11961_0_0j9 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11961_0_0v (by simp) n11961_0_0t9
private theorem n11961_0_0j4 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11961_valid endpointValue11962_valid endpointPass11961_4
private theorem n11961_0_0j10 : SpanFeatureComponent (atomOwner ⟨11961,by decide⟩) 140 (⟨235690399,335544320,by decide,by decide⟩ : ℚ) (⟨62145793,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11961_valid endpointValue11962_valid endpointPass11961_10
theorem atomReplay11961 : Numerics.SpanFeatureBounds (atomOwner ⟨11961,by decide⟩) (atomSpan ⟨11961,by decide⟩) (atomLeft ⟨11961,by decide⟩) (atomRight ⟨11961,by decide⟩) := by
  have hs : atomSpan ⟨11961,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11961,by decide⟩ = (⟨235690399,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11961,by decide⟩ = (⟨62145793,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11961_0_0j0
  · exact n11961_0_0j1
  · exact n11961_0_0j2
  · exact n11961_0_0j3
  · exact n11961_0_0j4
  · exact n11961_0_0j5
  · exact n11961_0_0j6
  · exact n11961_0_0j7
  · exact n11961_0_0j8
  · exact n11961_0_0j9
  · exact n11961_0_0j10
private theorem n11962_0_0j0 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t0
private theorem n11962_0_0j1 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t1
private theorem n11962_0_0j2 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t2
private theorem n11962_0_0j3 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t3
private theorem n11962_0_0j5 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t5
private theorem n11962_0_0j6 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11962_0_0v (fun _ => activeSpan140) n11962_0_0t6
private theorem n11962_0_0j7 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t7
private theorem n11962_0_0j8 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t8
private theorem n11962_0_0j9 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11962_0_0v (by simp) n11962_0_0t9
private theorem n11962_0_0j4 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11962_valid endpointValue11963_valid endpointPass11962_4
private theorem n11962_0_0j10 : SpanFeatureComponent (atomOwner ⟨11962,by decide⟩) 140 (⟨62145793,88473600,by decide,by decide⟩ : ℚ) (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11962_valid endpointValue11963_valid endpointPass11962_10
theorem atomReplay11962 : Numerics.SpanFeatureBounds (atomOwner ⟨11962,by decide⟩) (atomSpan ⟨11962,by decide⟩) (atomLeft ⟨11962,by decide⟩) (atomRight ⟨11962,by decide⟩) := by
  have hs : atomSpan ⟨11962,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11962,by decide⟩ = (⟨62145793,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11962,by decide⟩ = (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11962_0_0j0
  · exact n11962_0_0j1
  · exact n11962_0_0j2
  · exact n11962_0_0j3
  · exact n11962_0_0j4
  · exact n11962_0_0j5
  · exact n11962_0_0j6
  · exact n11962_0_0j7
  · exact n11962_0_0j8
  · exact n11962_0_0j9
  · exact n11962_0_0j10
private theorem n11963_0_0j0 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t0
private theorem n11963_0_0j1 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t1
private theorem n11963_0_0j2 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t2
private theorem n11963_0_0j3 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t3
private theorem n11963_0_0j5 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t5
private theorem n11963_0_0j6 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11963_0_0v (fun _ => activeSpan140) n11963_0_0t6
private theorem n11963_0_0j7 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t7
private theorem n11963_0_0j8 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t8
private theorem n11963_0_0j9 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11963_0_0v (by simp) n11963_0_0t9
private theorem n11963_0_0j4 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11963_valid endpointValue11964_valid endpointPass11963_4
private theorem n11963_0_0j10 : SpanFeatureComponent (atomOwner ⟨11963,by decide⟩) 140 (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) (⟨147312641,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11963_valid endpointValue11964_valid endpointPass11963_10
theorem atomReplay11963 : Numerics.SpanFeatureBounds (atomOwner ⟨11963,by decide⟩) (atomSpan ⟨11963,by decide⟩) (atomLeft ⟨11963,by decide⟩) (atomRight ⟨11963,by decide⟩) := by
  have hs : atomSpan ⟨11963,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11963,by decide⟩ = (⟨6363817643,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11963,by decide⟩ = (⟨147312641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11963_0_0j0
  · exact n11963_0_0j1
  · exact n11963_0_0j2
  · exact n11963_0_0j3
  · exact n11963_0_0j4
  · exact n11963_0_0j5
  · exact n11963_0_0j6
  · exact n11963_0_0j7
  · exact n11963_0_0j8
  · exact n11963_0_0j9
  · exact n11963_0_0j10
private theorem n11964_0_0j0 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t0
private theorem n11964_0_0j1 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t1
private theorem n11964_0_0j2 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t2
private theorem n11964_0_0j3 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t3
private theorem n11964_0_0j5 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t5
private theorem n11964_0_0j6 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11964_0_0v (fun _ => activeSpan140) n11964_0_0t6
private theorem n11964_0_0j7 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t7
private theorem n11964_0_0j8 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t8
private theorem n11964_0_0j9 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11964_0_0v (by simp) n11964_0_0t9
private theorem n11964_0_0j4 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11964_valid endpointValue11965_valid endpointPass11964_4
private theorem n11964_0_0j10 : SpanFeatureComponent (atomOwner ⟨11964,by decide⟩) 140 (⟨147312641,209715200,by decide,by decide⟩ : ℚ) (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11964_valid endpointValue11965_valid endpointPass11964_10
theorem atomReplay11964 : Numerics.SpanFeatureBounds (atomOwner ⟨11964,by decide⟩) (atomSpan ⟨11964,by decide⟩) (atomLeft ⟨11964,by decide⟩) (atomRight ⟨11964,by decide⟩) := by
  have hs : atomSpan ⟨11964,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11964,by decide⟩ = (⟨147312641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11964,by decide⟩ = (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11964_0_0j0
  · exact n11964_0_0j1
  · exact n11964_0_0j2
  · exact n11964_0_0j3
  · exact n11964_0_0j4
  · exact n11964_0_0j5
  · exact n11964_0_0j6
  · exact n11964_0_0j7
  · exact n11964_0_0j8
  · exact n11964_0_0j9
  · exact n11964_0_0j10
private theorem n11965_0_0j0 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t0
private theorem n11965_0_0j1 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t1
private theorem n11965_0_0j2 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t2
private theorem n11965_0_0j3 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t3
private theorem n11965_0_0j5 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t5
private theorem n11965_0_0j6 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11965_0_0v (fun _ => activeSpan140) n11965_0_0t6
private theorem n11965_0_0j7 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t7
private theorem n11965_0_0j8 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t8
private theorem n11965_0_0j9 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11965_0_0v (by simp) n11965_0_0t9
private theorem n11965_0_0j4 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11965_valid endpointValue11966_valid endpointPass11965_4
private theorem n11965_0_0j10 : SpanFeatureComponent (atomOwner ⟨11965,by decide⟩) 140 (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) (⟨99438797,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11965_valid endpointValue11966_valid endpointPass11965_10
theorem atomReplay11965 : Numerics.SpanFeatureBounds (atomOwner ⟨11965,by decide⟩) (atomSpan ⟨11965,by decide⟩) (atomLeft ⟨11965,by decide⟩) (atomRight ⟨11965,by decide⟩) := by
  have hs : atomSpan ⟨11965,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11965,by decide⟩ = (⟨31819972733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11965,by decide⟩ = (⟨99438797,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11965_0_0j0
  · exact n11965_0_0j1
  · exact n11965_0_0j2
  · exact n11965_0_0j3
  · exact n11965_0_0j4
  · exact n11965_0_0j5
  · exact n11965_0_0j6
  · exact n11965_0_0j7
  · exact n11965_0_0j8
  · exact n11965_0_0j9
  · exact n11965_0_0j10
private theorem n11966_0_0j0 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t0
private theorem n11966_0_0j1 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t1
private theorem n11966_0_0j2 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t2
private theorem n11966_0_0j3 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t3
private theorem n11966_0_0j5 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t5
private theorem n11966_0_0j6 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11966_0_0v (fun _ => activeSpan140) n11966_0_0t6
private theorem n11966_0_0j7 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t7
private theorem n11966_0_0j8 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t8
private theorem n11966_0_0j9 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11966_0_0v (by simp) n11966_0_0t9
private theorem n11966_0_0j4 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11966_valid endpointValue11967_valid endpointPass11966_4
private theorem n11966_0_0j10 : SpanFeatureComponent (atomOwner ⟨11966,by decide⟩) 140 (⟨99438797,141557760,by decide,by decide⟩ : ℚ) (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11966_valid endpointValue11967_valid endpointPass11966_10
theorem atomReplay11966 : Numerics.SpanFeatureBounds (atomOwner ⟨11966,by decide⟩) (atomSpan ⟨11966,by decide⟩) (atomLeft ⟨11966,by decide⟩) (atomRight ⟨11966,by decide⟩) := by
  have hs : atomSpan ⟨11966,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11966,by decide⟩ = (⟨99438797,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11966,by decide⟩ = (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11966_0_0j0
  · exact n11966_0_0j1
  · exact n11966_0_0j2
  · exact n11966_0_0j3
  · exact n11966_0_0j4
  · exact n11966_0_0j5
  · exact n11966_0_0j6
  · exact n11966_0_0j7
  · exact n11966_0_0j8
  · exact n11966_0_0j9
  · exact n11966_0_0j10
private theorem n11967_0_0j0 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t0
private theorem n11967_0_0j1 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t1
private theorem n11967_0_0j2 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t2
private theorem n11967_0_0j3 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t3
private theorem n11967_0_0j5 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t5
private theorem n11967_0_0j6 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11967_0_0v (fun _ => activeSpan140) n11967_0_0t6
private theorem n11967_0_0j7 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t7
private theorem n11967_0_0j8 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t8
private theorem n11967_0_0j9 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11967_0_0v (by simp) n11967_0_0t9
private theorem n11967_0_0j4 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11967_valid endpointValue11968_valid endpointPass11967_4
private theorem n11967_0_0j10 : SpanFeatureComponent (atomOwner ⟨11967,by decide⟩) 140 (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11967_valid endpointValue11968_valid endpointPass11967_10
theorem atomReplay11967 : Numerics.SpanFeatureBounds (atomOwner ⟨11967,by decide⟩) (atomSpan ⟨11967,by decide⟩) (atomLeft ⟨11967,by decide⟩) (atomRight ⟨11967,by decide⟩) := by
  have hs : atomSpan ⟨11967,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11967,by decide⟩ = (⟨1178550273,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11967,by decide⟩ = (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11967_0_0j0
  · exact n11967_0_0j1
  · exact n11967_0_0j2
  · exact n11967_0_0j3
  · exact n11967_0_0j4
  · exact n11967_0_0j5
  · exact n11967_0_0j6
  · exact n11967_0_0j7
  · exact n11967_0_0j8
  · exact n11967_0_0j9
  · exact n11967_0_0j10

theorem replayPart373 : CoversIndices AtomReplayed 11936 11968 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11936 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11936
  · intro h
    exact atomReplay11937
  · intro h
    exact atomReplay11938
  · intro h
    exact atomReplay11939
  · intro h
    exact atomReplay11940
  · intro h
    exact atomReplay11941
  · intro h
    exact atomReplay11942
  · intro h
    exact atomReplay11943
  · intro h
    exact atomReplay11944
  · intro h
    exact atomReplay11945
  · intro h
    exact atomReplay11946
  · intro h
    exact atomReplay11947
  · intro h
    exact atomReplay11948
  · intro h
    exact atomReplay11949
  · intro h
    exact atomReplay11950
  · intro h
    exact atomReplay11951
  · intro h
    exact atomReplay11952
  · intro h
    exact atomReplay11953
  · intro h
    exact atomReplay11954
  · intro h
    exact atomReplay11955
  · intro h
    exact atomReplay11956
  · intro h
    exact atomReplay11957
  · intro h
    exact atomReplay11958
  · intro h
    exact atomReplay11959
  · intro h
    exact atomReplay11960
  · intro h
    exact atomReplay11961
  · intro h
    exact atomReplay11962
  · intro h
    exact atomReplay11963
  · intro h
    exact atomReplay11964
  · intro h
    exact atomReplay11965
  · intro h
    exact atomReplay11966
  · intro h
    exact atomReplay11967
end Frankl.CertificateFeature
