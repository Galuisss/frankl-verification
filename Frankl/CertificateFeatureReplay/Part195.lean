import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part195
import Frankl.CertificateFeatureReplay.Part193
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6240_0_0j0 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t0
private theorem n6240_0_0j1 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t1
private theorem n6240_0_0j2 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t2
private theorem n6240_0_0j3 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t3
private theorem n6240_0_0j5 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t5
private theorem n6240_0_0j6 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6240_0_0v (fun _ => activeSpan130) n6240_0_0t6
private theorem n6240_0_0j7 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t7
private theorem n6240_0_0j8 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t8
private theorem n6240_0_0j9 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6240_0_0v (by simp) n6240_0_0t9
private theorem n6240_0_0j4 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6240_valid endpointValue6241_valid endpointPass6240_4
private theorem n6240_0_0j10 : SpanFeatureComponent (atomOwner ⟨6240,by decide⟩) 130 (⟨18420629,28311552,by decide,by decide⟩ : ℚ) (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6240_valid endpointValue6241_valid endpointPass6240_10
theorem atomReplay6240 : Numerics.SpanFeatureBounds (atomOwner ⟨6240,by decide⟩) (atomSpan ⟨6240,by decide⟩) (atomLeft ⟨6240,by decide⟩) (atomRight ⟨6240,by decide⟩) := by
  have hs : atomSpan ⟨6240,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6240,by decide⟩ = (⟨18420629,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6240,by decide⟩ = (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6240_0_0j0
  · exact n6240_0_0j1
  · exact n6240_0_0j2
  · exact n6240_0_0j3
  · exact n6240_0_0j4
  · exact n6240_0_0j5
  · exact n6240_0_0j6
  · exact n6240_0_0j7
  · exact n6240_0_0j8
  · exact n6240_0_0j9
  · exact n6240_0_0j10
private theorem n6241_0_0j0 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t0
private theorem n6241_0_0j1 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t1
private theorem n6241_0_0j2 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t2
private theorem n6241_0_0j3 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t3
private theorem n6241_0_0j5 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t5
private theorem n6241_0_0j6 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6241_0_0v (fun _ => activeSpan130) n6241_0_0t6
private theorem n6241_0_0j7 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t7
private theorem n6241_0_0j8 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t8
private theorem n6241_0_0j9 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6241_0_0v (by simp) n6241_0_0t9
private theorem n6241_0_0j4 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6241_valid endpointValue6242_valid endpointPass6241_4
private theorem n6241_0_0j10 : SpanFeatureComponent (atomOwner ⟨6241,by decide⟩) 130 (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) (⟨136451963,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6241_valid endpointValue6242_valid endpointPass6241_10
theorem atomReplay6241 : Numerics.SpanFeatureBounds (atomOwner ⟨6241,by decide⟩) (atomSpan ⟨6241,by decide⟩) (atomLeft ⟨6241,by decide⟩) (atomRight ⟨6241,by decide⟩) := by
  have hs : atomSpan ⟨6241,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6241,by decide⟩ = (⟨29473314571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6241,by decide⟩ = (⟨136451963,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6241_0_0j0
  · exact n6241_0_0j1
  · exact n6241_0_0j2
  · exact n6241_0_0j3
  · exact n6241_0_0j4
  · exact n6241_0_0j5
  · exact n6241_0_0j6
  · exact n6241_0_0j7
  · exact n6241_0_0j8
  · exact n6241_0_0j9
  · exact n6241_0_0j10
private theorem n6242_0_0j0 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t0
private theorem n6242_0_0j1 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t1
private theorem n6242_0_0j2 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t2
private theorem n6242_0_0j3 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t3
private theorem n6242_0_0j5 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t5
private theorem n6242_0_0j6 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6242_0_0v (fun _ => activeSpan130) n6242_0_0t6
private theorem n6242_0_0j7 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t7
private theorem n6242_0_0j8 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t8
private theorem n6242_0_0j9 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6242_0_0v (by simp) n6242_0_0t9
private theorem n6242_0_0j4 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6242_valid endpointValue6243_valid endpointPass6242_4
private theorem n6242_0_0j10 : SpanFeatureComponent (atomOwner ⟨6242,by decide⟩) 130 (⟨136451963,209715200,by decide,by decide⟩ : ℚ) (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6242_valid endpointValue6243_valid endpointPass6242_10
theorem atomReplay6242 : Numerics.SpanFeatureBounds (atomOwner ⟨6242,by decide⟩) (atomSpan ⟨6242,by decide⟩) (atomLeft ⟨6242,by decide⟩) (atomRight ⟨6242,by decide⟩) := by
  have hs : atomSpan ⟨6242,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6242,by decide⟩ = (⟨136451963,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6242,by decide⟩ = (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6242_0_0j0
  · exact n6242_0_0j1
  · exact n6242_0_0j2
  · exact n6242_0_0j3
  · exact n6242_0_0j4
  · exact n6242_0_0j5
  · exact n6242_0_0j6
  · exact n6242_0_0j7
  · exact n6242_0_0j8
  · exact n6242_0_0j9
  · exact n6242_0_0j10
private theorem n6243_0_0j0 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t0
private theorem n6243_0_0j1 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t1
private theorem n6243_0_0j2 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t2
private theorem n6243_0_0j3 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t3
private theorem n6243_0_0j5 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t5
private theorem n6243_0_0j6 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6243_0_0v (fun _ => activeSpan130) n6243_0_0t6
private theorem n6243_0_0j7 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t7
private theorem n6243_0_0j8 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t8
private theorem n6243_0_0j9 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6243_0_0v (by simp) n6243_0_0t9
private theorem n6243_0_0j4 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6243_valid endpointValue6244_valid endpointPass6243_4
private theorem n6243_0_0j10 : SpanFeatureComponent (atomOwner ⟨6243,by decide⟩) 130 (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) (⟨7195861,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6243_valid endpointValue6244_valid endpointPass6243_10
theorem atomReplay6243 : Numerics.SpanFeatureBounds (atomOwner ⟨6243,by decide⟩) (atomSpan ⟨6243,by decide⟩) (atomLeft ⟨6243,by decide⟩) (atomRight ⟨6243,by decide⟩) := by
  have hs : atomSpan ⟨6243,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6243,by decide⟩ = (⟨5894786941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6243,by decide⟩ = (⟨7195861,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6243_0_0j0
  · exact n6243_0_0j1
  · exact n6243_0_0j2
  · exact n6243_0_0j3
  · exact n6243_0_0j4
  · exact n6243_0_0j5
  · exact n6243_0_0j6
  · exact n6243_0_0j7
  · exact n6243_0_0j8
  · exact n6243_0_0j9
  · exact n6243_0_0j10
private theorem n6244_0_0j0 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t0
private theorem n6244_0_0j1 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t1
private theorem n6244_0_0j2 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t2
private theorem n6244_0_0j3 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t3
private theorem n6244_0_0j5 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t5
private theorem n6244_0_0j6 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6244_0_0v (fun _ => activeSpan130) n6244_0_0t6
private theorem n6244_0_0j7 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t7
private theorem n6244_0_0j8 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t8
private theorem n6244_0_0j9 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6244_0_0v (by simp) n6244_0_0t9
private theorem n6244_0_0j4 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6244_valid endpointValue6245_valid endpointPass6244_4
private theorem n6244_0_0j10 : SpanFeatureComponent (atomOwner ⟨6244,by decide⟩) 130 (⟨7195861,11059200,by decide,by decide⟩ : ℚ) (⟨218330073,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6244_valid endpointValue6245_valid endpointPass6244_10
theorem atomReplay6244 : Numerics.SpanFeatureBounds (atomOwner ⟨6244,by decide⟩) (atomSpan ⟨6244,by decide⟩) (atomLeft ⟨6244,by decide⟩) (atomRight ⟨6244,by decide⟩) := by
  have hs : atomSpan ⟨6244,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6244,by decide⟩ = (⟨7195861,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6244,by decide⟩ = (⟨218330073,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6244_0_0j0
  · exact n6244_0_0j1
  · exact n6244_0_0j2
  · exact n6244_0_0j3
  · exact n6244_0_0j4
  · exact n6244_0_0j5
  · exact n6244_0_0j6
  · exact n6244_0_0j7
  · exact n6244_0_0j8
  · exact n6244_0_0j9
  · exact n6244_0_0j10
private theorem n6245_0_0j0 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t0
private theorem n6245_0_0j1 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t1
private theorem n6245_0_0j2 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t2
private theorem n6245_0_0j3 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t3
private theorem n6245_0_0j5 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t5
private theorem n6245_0_0j6 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6245_0_0v (fun _ => activeSpan130) n6245_0_0t6
private theorem n6245_0_0j7 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t7
private theorem n6245_0_0j8 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t8
private theorem n6245_0_0j9 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6245_0_0v (by simp) n6245_0_0t9
private theorem n6245_0_0j4 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6245_valid endpointValue6246_valid endpointPass6245_4
private theorem n6245_0_0j10 : SpanFeatureComponent (atomOwner ⟨6245,by decide⟩) 130 (⟨218330073,335544320,by decide,by decide⟩ : ℚ) (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6245_valid endpointValue6246_valid endpointPass6245_10
theorem atomReplay6245 : Numerics.SpanFeatureBounds (atomOwner ⟨6245,by decide⟩) (atomSpan ⟨6245,by decide⟩) (atomLeft ⟨6245,by decide⟩) (atomRight ⟨6245,by decide⟩) := by
  have hs : atomSpan ⟨6245,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6245,by decide⟩ = (⟨218330073,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6245,by decide⟩ = (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6245_0_0j0
  · exact n6245_0_0j1
  · exact n6245_0_0j2
  · exact n6245_0_0j3
  · exact n6245_0_0j4
  · exact n6245_0_0j5
  · exact n6245_0_0j6
  · exact n6245_0_0j7
  · exact n6245_0_0j8
  · exact n6245_0_0j9
  · exact n6245_0_0j10
private theorem n6246_0_0j0 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t0
private theorem n6246_0_0j1 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t1
private theorem n6246_0_0j2 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t2
private theorem n6246_0_0j3 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t3
private theorem n6246_0_0j5 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t5
private theorem n6246_0_0j6 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6246_0_0v (fun _ => activeSpan130) n6246_0_0t6
private theorem n6246_0_0j7 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t7
private theorem n6246_0_0j8 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t8
private theorem n6246_0_0j9 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6246_0_0v (by simp) n6246_0_0t9
private theorem n6246_0_0j4 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6246_valid endpointValue6247_valid endpointPass6246_4
private theorem n6246_0_0j10 : SpanFeatureComponent (atomOwner ⟨6246,by decide⟩) 130 (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6246_valid endpointValue6247_valid endpointPass6246_10
theorem atomReplay6246 : Numerics.SpanFeatureBounds (atomOwner ⟨6246,by decide⟩) (atomSpan ⟨6246,by decide⟩) (atomLeft ⟨6246,by decide⟩) (atomRight ⟨6246,by decide⟩) := by
  have hs : atomSpan ⟨6246,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6246,by decide⟩ = (⟨3684359287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6246,by decide⟩ = (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6246_0_0j0
  · exact n6246_0_0j1
  · exact n6246_0_0j2
  · exact n6246_0_0j3
  · exact n6246_0_0j4
  · exact n6246_0_0j5
  · exact n6246_0_0j6
  · exact n6246_0_0j7
  · exact n6246_0_0j8
  · exact n6246_0_0j9
  · exact n6246_0_0j10
private theorem n6247_0_0j0 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t0
private theorem n6247_0_0j1 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t1
private theorem n6247_0_0j2 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t2
private theorem n6247_0_0j3 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t3
private theorem n6247_0_0j5 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t5
private theorem n6247_0_0j6 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6247_0_0v (fun _ => activeSpan130) n6247_0_0t6
private theorem n6247_0_0j7 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t7
private theorem n6247_0_0j8 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t8
private theorem n6247_0_0j9 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6247_0_0v (by simp) n6247_0_0t9
private theorem n6247_0_0j4 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6247_valid endpointValue6248_valid endpointPass6247_4
private theorem n6247_0_0j10 : SpanFeatureComponent (atomOwner ⟨6247,by decide⟩) 130 (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) (⟨3411517,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6247_valid endpointValue6248_valid endpointPass6247_10
theorem atomReplay6247 : Numerics.SpanFeatureBounds (atomOwner ⟨6247,by decide⟩) (atomSpan ⟨6247,by decide⟩) (atomLeft ⟨6247,by decide⟩) (atomRight ⟨6247,by decide⟩) := by
  have hs : atomSpan ⟨6247,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6247,by decide⟩ = (⟨29475189973,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6247,by decide⟩ = (⟨3411517,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6247_0_0j0
  · exact n6247_0_0j1
  · exact n6247_0_0j2
  · exact n6247_0_0j3
  · exact n6247_0_0j4
  · exact n6247_0_0j5
  · exact n6247_0_0j6
  · exact n6247_0_0j7
  · exact n6247_0_0j8
  · exact n6247_0_0j9
  · exact n6247_0_0j10
private theorem n6248_0_0j0 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t0
private theorem n6248_0_0j1 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t1
private theorem n6248_0_0j2 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t2
private theorem n6248_0_0j3 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t3
private theorem n6248_0_0j5 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t5
private theorem n6248_0_0j6 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6248_0_0v (fun _ => activeSpan130) n6248_0_0t6
private theorem n6248_0_0j7 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t7
private theorem n6248_0_0j8 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t8
private theorem n6248_0_0j9 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6248_0_0v (by simp) n6248_0_0t9
private theorem n6248_0_0j4 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6248_valid endpointValue6249_valid endpointPass6248_4
private theorem n6248_0_0j10 : SpanFeatureComponent (atomOwner ⟨6248,by decide⟩) 130 (⟨3411517,5242880,by decide,by decide⟩ : ℚ) (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6248_valid endpointValue6249_valid endpointPass6248_10
theorem atomReplay6248 : Numerics.SpanFeatureBounds (atomOwner ⟨6248,by decide⟩) (atomSpan ⟨6248,by decide⟩) (atomLeft ⟨6248,by decide⟩) (atomRight ⟨6248,by decide⟩) := by
  have hs : atomSpan ⟨6248,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6248,by decide⟩ = (⟨3411517,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6248,by decide⟩ = (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6248_0_0j0
  · exact n6248_0_0j1
  · exact n6248_0_0j2
  · exact n6248_0_0j3
  · exact n6248_0_0j4
  · exact n6248_0_0j5
  · exact n6248_0_0j6
  · exact n6248_0_0j7
  · exact n6248_0_0j8
  · exact n6248_0_0j9
  · exact n6248_0_0j10
private theorem n6249_0_0j0 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t0
private theorem n6249_0_0j1 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t1
private theorem n6249_0_0j2 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t2
private theorem n6249_0_0j3 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t3
private theorem n6249_0_0j5 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t5
private theorem n6249_0_0j6 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6249_0_0v (fun _ => activeSpan130) n6249_0_0t6
private theorem n6249_0_0j7 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t7
private theorem n6249_0_0j8 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t8
private theorem n6249_0_0j9 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6249_0_0v (by simp) n6249_0_0t9
private theorem n6249_0_0j4 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6249_valid endpointValue6250_valid endpointPass6249_4
private theorem n6249_0_0j10 : SpanFeatureComponent (atomOwner ⟨6249,by decide⟩) 130 (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6249_valid endpointValue6250_valid endpointPass6249_10
theorem atomReplay6249 : Numerics.SpanFeatureBounds (atomOwner ⟨6249,by decide⟩) (atomSpan ⟨6249,by decide⟩) (atomLeft ⟨6249,by decide⟩) (atomRight ⟨6249,by decide⟩) := by
  have hs : atomSpan ⟨6249,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6249,by decide⟩ = (⟨29475825011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6249,by decide⟩ = (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6249_0_0j0
  · exact n6249_0_0j1
  · exact n6249_0_0j2
  · exact n6249_0_0j3
  · exact n6249_0_0j4
  · exact n6249_0_0j5
  · exact n6249_0_0j6
  · exact n6249_0_0j7
  · exact n6249_0_0j8
  · exact n6249_0_0j9
  · exact n6249_0_0j10
private theorem n6250_0_0j0 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t0
private theorem n6250_0_0j1 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t1
private theorem n6250_0_0j2 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t2
private theorem n6250_0_0j3 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t3
private theorem n6250_0_0j5 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t5
private theorem n6250_0_0j6 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6250_0_0v (fun _ => activeSpan130) n6250_0_0t6
private theorem n6250_0_0j7 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t7
private theorem n6250_0_0j8 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t8
private theorem n6250_0_0j9 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6250_0_0v (by simp) n6250_0_0t9
private theorem n6250_0_0j4 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6250_valid endpointValue6251_valid endpointPass6250_4
private theorem n6250_0_0j10 : SpanFeatureComponent (atomOwner ⟨6250,by decide⟩) 130 (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6250_valid endpointValue6251_valid endpointPass6250_10
theorem atomReplay6250 : Numerics.SpanFeatureBounds (atomOwner ⟨6250,by decide⟩) (atomSpan ⟨6250,by decide⟩) (atomLeft ⟨6250,by decide⟩) (atomRight ⟨6250,by decide⟩) := by
  have hs : atomSpan ⟨6250,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6250,by decide⟩ = (⟨736903609,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6250,by decide⟩ = (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6250_0_0j0
  · exact n6250_0_0j1
  · exact n6250_0_0j2
  · exact n6250_0_0j3
  · exact n6250_0_0j4
  · exact n6250_0_0j5
  · exact n6250_0_0j6
  · exact n6250_0_0j7
  · exact n6250_0_0j8
  · exact n6250_0_0j9
  · exact n6250_0_0j10
private theorem n6251_0_0j0 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t0
private theorem n6251_0_0j1 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t1
private theorem n6251_0_0j2 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t2
private theorem n6251_0_0j3 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t3
private theorem n6251_0_0j5 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t5
private theorem n6251_0_0j6 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6251_0_0v (fun _ => activeSpan130) n6251_0_0t6
private theorem n6251_0_0j7 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t7
private theorem n6251_0_0j8 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t8
private theorem n6251_0_0j9 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6251_0_0v (by simp) n6251_0_0t9
private theorem n6251_0_0j4 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6251_valid endpointValue6252_valid endpointPass6251_4
private theorem n6251_0_0j10 : SpanFeatureComponent (atomOwner ⟨6251,by decide⟩) 130 (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) (⟨57571849,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6251_valid endpointValue6252_valid endpointPass6251_10
theorem atomReplay6251 : Numerics.SpanFeatureBounds (atomOwner ⟨6251,by decide⟩) (atomSpan ⟨6251,by decide⟩) (atomLeft ⟨6251,by decide⟩) (atomRight ⟨6251,by decide⟩) := by
  have hs : atomSpan ⟨6251,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6251,by decide⟩ = (⟨1091720923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6251,by decide⟩ = (⟨57571849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6251_0_0j0
  · exact n6251_0_0j1
  · exact n6251_0_0j2
  · exact n6251_0_0j3
  · exact n6251_0_0j4
  · exact n6251_0_0j5
  · exact n6251_0_0j6
  · exact n6251_0_0j7
  · exact n6251_0_0j8
  · exact n6251_0_0j9
  · exact n6251_0_0j10
private theorem n6252_0_0j0 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t0
private theorem n6252_0_0j1 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t1
private theorem n6252_0_0j2 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t2
private theorem n6252_0_0j3 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t3
private theorem n6252_0_0j5 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t5
private theorem n6252_0_0j6 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6252_0_0v (fun _ => activeSpan130) n6252_0_0t6
private theorem n6252_0_0j7 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t7
private theorem n6252_0_0j8 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t8
private theorem n6252_0_0j9 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6252_0_0v (by simp) n6252_0_0t9
private theorem n6252_0_0j4 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6252_valid endpointValue6253_valid endpointPass6252_4
private theorem n6252_0_0j10 : SpanFeatureComponent (atomOwner ⟨6252,by decide⟩) 130 (⟨57571849,88473600,by decide,by decide⟩ : ℚ) (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6252_valid endpointValue6253_valid endpointPass6252_10
theorem atomReplay6252 : Numerics.SpanFeatureBounds (atomOwner ⟨6252,by decide⟩) (atomSpan ⟨6252,by decide⟩) (atomLeft ⟨6252,by decide⟩) (atomRight ⟨6252,by decide⟩) := by
  have hs : atomSpan ⟨6252,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6252,by decide⟩ = (⟨57571849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6252,by decide⟩ = (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6252_0_0j0
  · exact n6252_0_0j1
  · exact n6252_0_0j2
  · exact n6252_0_0j3
  · exact n6252_0_0j4
  · exact n6252_0_0j5
  · exact n6252_0_0j6
  · exact n6252_0_0j7
  · exact n6252_0_0j8
  · exact n6252_0_0j9
  · exact n6252_0_0j10
private theorem n6253_0_0j0 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t0
private theorem n6253_0_0j1 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t1
private theorem n6253_0_0j2 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t2
private theorem n6253_0_0j3 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t3
private theorem n6253_0_0j5 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t5
private theorem n6253_0_0j6 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6253_0_0v (fun _ => activeSpan130) n6253_0_0t6
private theorem n6253_0_0j7 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t7
private theorem n6253_0_0j8 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t8
private theorem n6253_0_0j9 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6253_0_0v (by simp) n6253_0_0t9
private theorem n6253_0_0j4 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6253_valid endpointValue6254_valid endpointPass6253_4
private theorem n6253_0_0j10 : SpanFeatureComponent (atomOwner ⟨6253,by decide⟩) 130 (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) (⟨136469601,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6253_valid endpointValue6254_valid endpointPass6253_10
theorem atomReplay6253 : Numerics.SpanFeatureBounds (atomOwner ⟨6253,by decide⟩) (atomSpan ⟨6253,by decide⟩) (atomLeft ⟨6253,by decide⟩) (atomRight ⟨6253,by decide⟩) := by
  have hs : atomSpan ⟨6253,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6253,by decide⟩ = (⟨5895421931,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6253,by decide⟩ = (⟨136469601,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6253_0_0j0
  · exact n6253_0_0j1
  · exact n6253_0_0j2
  · exact n6253_0_0j3
  · exact n6253_0_0j4
  · exact n6253_0_0j5
  · exact n6253_0_0j6
  · exact n6253_0_0j7
  · exact n6253_0_0j8
  · exact n6253_0_0j9
  · exact n6253_0_0j10
private theorem n6254_0_0j0 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t0
private theorem n6254_0_0j1 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t1
private theorem n6254_0_0j2 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t2
private theorem n6254_0_0j3 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t3
private theorem n6254_0_0j5 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t5
private theorem n6254_0_0j6 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6254_0_0v (fun _ => activeSpan130) n6254_0_0t6
private theorem n6254_0_0j7 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t7
private theorem n6254_0_0j8 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t8
private theorem n6254_0_0j9 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6254_0_0v (by simp) n6254_0_0t9
private theorem n6254_0_0j4 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6254_valid endpointValue6255_valid endpointPass6254_4
private theorem n6254_0_0j10 : SpanFeatureComponent (atomOwner ⟨6254,by decide⟩) 130 (⟨136469601,209715200,by decide,by decide⟩ : ℚ) (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6254_valid endpointValue6255_valid endpointPass6254_10
theorem atomReplay6254 : Numerics.SpanFeatureBounds (atomOwner ⟨6254,by decide⟩) (atomSpan ⟨6254,by decide⟩) (atomLeft ⟨6254,by decide⟩) (atomRight ⟨6254,by decide⟩) := by
  have hs : atomSpan ⟨6254,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6254,by decide⟩ = (⟨136469601,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6254,by decide⟩ = (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6254_0_0j0
  · exact n6254_0_0j1
  · exact n6254_0_0j2
  · exact n6254_0_0j3
  · exact n6254_0_0j4
  · exact n6254_0_0j5
  · exact n6254_0_0j6
  · exact n6254_0_0j7
  · exact n6254_0_0j8
  · exact n6254_0_0j9
  · exact n6254_0_0j10
private theorem n6255_0_0j0 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t0
private theorem n6255_0_0j1 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t1
private theorem n6255_0_0j2 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t2
private theorem n6255_0_0j3 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t3
private theorem n6255_0_0j5 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t5
private theorem n6255_0_0j6 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6255_0_0v (fun _ => activeSpan130) n6255_0_0t6
private theorem n6255_0_0j7 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t7
private theorem n6255_0_0j8 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t8
private theorem n6255_0_0j9 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6255_0_0v (by simp) n6255_0_0t9
private theorem n6255_0_0j4 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6255_valid endpointValue6256_valid endpointPass6255_4
private theorem n6255_0_0j10 : SpanFeatureComponent (atomOwner ⟨6255,by decide⟩) 130 (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) (⟨460595089,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6255_valid endpointValue6256_valid endpointPass6255_10
theorem atomReplay6255 : Numerics.SpanFeatureBounds (atomOwner ⟨6255,by decide⟩) (atomSpan ⟨6255,by decide⟩) (atomLeft ⟨6255,by decide⟩) (atomRight ⟨6255,by decide⟩) := by
  have hs : atomSpan ⟨6255,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6255,by decide⟩ = (⟨5895551833,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6255,by decide⟩ = (⟨460595089,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6255_0_0j0
  · exact n6255_0_0j1
  · exact n6255_0_0j2
  · exact n6255_0_0j3
  · exact n6255_0_0j4
  · exact n6255_0_0j5
  · exact n6255_0_0j6
  · exact n6255_0_0j7
  · exact n6255_0_0j8
  · exact n6255_0_0j9
  · exact n6255_0_0j10
private theorem n6256_0_0j0 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t0
private theorem n6256_0_0j1 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t1
private theorem n6256_0_0j2 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t2
private theorem n6256_0_0j3 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t3
private theorem n6256_0_0j5 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t5
private theorem n6256_0_0j6 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6256_0_0v (fun _ => activeSpan130) n6256_0_0t6
private theorem n6256_0_0j7 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t7
private theorem n6256_0_0j8 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t8
private theorem n6256_0_0j9 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6256_0_0v (by simp) n6256_0_0t9
private theorem n6256_0_0j4 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6256_valid endpointValue6257_valid endpointPass6256_4
private theorem n6256_0_0j10 : SpanFeatureComponent (atomOwner ⟨6256,by decide⟩) 130 (⟨460595089,707788800,by decide,by decide⟩ : ℚ) (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6256_valid endpointValue6257_valid endpointPass6256_10
theorem atomReplay6256 : Numerics.SpanFeatureBounds (atomOwner ⟨6256,by decide⟩) (atomSpan ⟨6256,by decide⟩) (atomLeft ⟨6256,by decide⟩) (atomRight ⟨6256,by decide⟩) := by
  have hs : atomSpan ⟨6256,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6256,by decide⟩ = (⟨460595089,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6256,by decide⟩ = (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6256_0_0j0
  · exact n6256_0_0j1
  · exact n6256_0_0j2
  · exact n6256_0_0j3
  · exact n6256_0_0j4
  · exact n6256_0_0j5
  · exact n6256_0_0j6
  · exact n6256_0_0j7
  · exact n6256_0_0j8
  · exact n6256_0_0j9
  · exact n6256_0_0j10
private theorem n6257_0_0j0 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t0
private theorem n6257_0_0j1 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t1
private theorem n6257_0_0j2 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t2
private theorem n6257_0_0j3 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t3
private theorem n6257_0_0j5 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t5
private theorem n6257_0_0j6 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6257_0_0v (fun _ => activeSpan130) n6257_0_0t6
private theorem n6257_0_0j7 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t7
private theorem n6257_0_0j8 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t8
private theorem n6257_0_0j9 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6257_0_0v (by simp) n6257_0_0t9
private theorem n6257_0_0j4 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6257_valid endpointValue6258_valid endpointPass6257_4
private theorem n6257_0_0j10 : SpanFeatureComponent (atomOwner ⟨6257,by decide⟩) 130 (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6257_valid endpointValue6258_valid endpointPass6257_10
theorem atomReplay6257 : Numerics.SpanFeatureBounds (atomOwner ⟨6257,by decide⟩) (atomSpan ⟨6257,by decide⟩) (atomLeft ⟨6257,by decide⟩) (atomRight ⟨6257,by decide⟩) := by
  have hs : atomSpan ⟨6257,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6257,by decide⟩ = (⟨1091793089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6257,by decide⟩ = (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6257_0_0j0
  · exact n6257_0_0j1
  · exact n6257_0_0j2
  · exact n6257_0_0j3
  · exact n6257_0_0j4
  · exact n6257_0_0j5
  · exact n6257_0_0j6
  · exact n6257_0_0j7
  · exact n6257_0_0j8
  · exact n6257_0_0j9
  · exact n6257_0_0j10
private theorem n6258_0_0j0 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t0
private theorem n6258_0_0j1 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t1
private theorem n6258_0_0j2 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t2
private theorem n6258_0_0j3 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t3
private theorem n6258_0_0j5 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t5
private theorem n6258_0_0j6 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6258_0_0v (fun _ => activeSpan130) n6258_0_0t6
private theorem n6258_0_0j7 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t7
private theorem n6258_0_0j8 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t8
private theorem n6258_0_0j9 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6258_0_0v (by simp) n6258_0_0t9
private theorem n6258_0_0j4 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6258_valid endpointValue6259_valid endpointPass6258_4
private theorem n6258_0_0j10 : SpanFeatureComponent (atomOwner ⟨6258,by decide⟩) 130 (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6258_valid endpointValue6259_valid endpointPass6258_10
theorem atomReplay6258 : Numerics.SpanFeatureBounds (atomOwner ⟨6258,by decide⟩) (atomSpan ⟨6258,by decide⟩) (atomLeft ⟨6258,by decide⟩) (atomRight ⟨6258,by decide⟩) := by
  have hs : atomSpan ⟨6258,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6258,by decide⟩ = (⟨736968557,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6258,by decide⟩ = (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6258_0_0j0
  · exact n6258_0_0j1
  · exact n6258_0_0j2
  · exact n6258_0_0j3
  · exact n6258_0_0j4
  · exact n6258_0_0j5
  · exact n6258_0_0j6
  · exact n6258_0_0j7
  · exact n6258_0_0j8
  · exact n6258_0_0j9
  · exact n6258_0_0j10
private theorem n6259_0_0j0 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t0
private theorem n6259_0_0j1 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t1
private theorem n6259_0_0j2 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t2
private theorem n6259_0_0j3 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t3
private theorem n6259_0_0j5 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t5
private theorem n6259_0_0j6 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6259_0_0v (fun _ => activeSpan130) n6259_0_0t6
private theorem n6259_0_0j7 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t7
private theorem n6259_0_0j8 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t8
private theorem n6259_0_0j9 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6259_0_0v (by simp) n6259_0_0t9
private theorem n6259_0_0j4 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6259_valid endpointValue6260_valid endpointPass6259_4
private theorem n6259_0_0j10 : SpanFeatureComponent (atomOwner ⟨6259,by decide⟩) 130 (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) (⟨833,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6259_valid endpointValue6260_valid endpointPass6259_10
theorem atomReplay6259 : Numerics.SpanFeatureBounds (atomOwner ⟨6259,by decide⟩) (atomSpan ⟨6259,by decide⟩) (atomLeft ⟨6259,by decide⟩) (atomRight ⟨6259,by decide⟩) := by
  have hs : atomSpan ⟨6259,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6259,by decide⟩ = (⟨29479072321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6259,by decide⟩ = (⟨833,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6259_0_0j0
  · exact n6259_0_0j1
  · exact n6259_0_0j2
  · exact n6259_0_0j3
  · exact n6259_0_0j4
  · exact n6259_0_0j5
  · exact n6259_0_0j6
  · exact n6259_0_0j7
  · exact n6259_0_0j8
  · exact n6259_0_0j9
  · exact n6259_0_0j10
private theorem n6260_0_0j0 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t0
private theorem n6260_0_0j1 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t1
private theorem n6260_0_0j2 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t2
private theorem n6260_0_0j3 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t3
private theorem n6260_0_0j5 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t5
private theorem n6260_0_0j6 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6260_0_0v (fun _ => activeSpan130) n6260_0_0t6
private theorem n6260_0_0j7 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t7
private theorem n6260_0_0j8 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t8
private theorem n6260_0_0j9 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6260_0_0v (by simp) n6260_0_0t9
private theorem n6260_0_0j4 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6260_valid endpointValue6261_valid endpointPass6260_4
private theorem n6260_0_0j10 : SpanFeatureComponent (atomOwner ⟨6260,by decide⟩) 130 (⟨833,1280,by decide,by decide⟩ : ℚ) (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6260_valid endpointValue6261_valid endpointPass6260_10
theorem atomReplay6260 : Numerics.SpanFeatureBounds (atomOwner ⟨6260,by decide⟩) (atomSpan ⟨6260,by decide⟩) (atomLeft ⟨6260,by decide⟩) (atomRight ⟨6260,by decide⟩) := by
  have hs : atomSpan ⟨6260,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6260,by decide⟩ = (⟨833,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6260,by decide⟩ = (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6260_0_0j0
  · exact n6260_0_0j1
  · exact n6260_0_0j2
  · exact n6260_0_0j3
  · exact n6260_0_0j4
  · exact n6260_0_0j5
  · exact n6260_0_0j6
  · exact n6260_0_0j7
  · exact n6260_0_0j8
  · exact n6260_0_0j9
  · exact n6260_0_0j10
private theorem n6261_0_0j0 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t0
private theorem n6261_0_0j1 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t1
private theorem n6261_0_0j2 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t2
private theorem n6261_0_0j3 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t3
private theorem n6261_0_0j5 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t5
private theorem n6261_0_0j6 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6261_0_0v (fun _ => activeSpan130) n6261_0_0t6
private theorem n6261_0_0j7 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t7
private theorem n6261_0_0j8 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t8
private theorem n6261_0_0j9 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6261_0_0v (by simp) n6261_0_0t9
private theorem n6261_0_0j4 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6261_valid endpointValue6262_valid endpointPass6261_4
private theorem n6261_0_0j10 : SpanFeatureComponent (atomOwner ⟨6261,by decide⟩) 130 (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6261_valid endpointValue6262_valid endpointPass6261_10
theorem atomReplay6261 : Numerics.SpanFeatureBounds (atomOwner ⟨6261,by decide⟩) (atomSpan ⟨6261,by decide⟩) (atomLeft ⟨6261,by decide⟩) (atomRight ⟨6261,by decide⟩) := by
  have hs : atomSpan ⟨6261,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6261,by decide⟩ = (⟨29479735871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6261,by decide⟩ = (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6261_0_0j0
  · exact n6261_0_0j1
  · exact n6261_0_0j2
  · exact n6261_0_0j3
  · exact n6261_0_0j4
  · exact n6261_0_0j5
  · exact n6261_0_0j6
  · exact n6261_0_0j7
  · exact n6261_0_0j8
  · exact n6261_0_0j9
  · exact n6261_0_0j10
private theorem n6262_0_0j0 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t0
private theorem n6262_0_0j1 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t1
private theorem n6262_0_0j2 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t2
private theorem n6262_0_0j3 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t3
private theorem n6262_0_0j5 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t5
private theorem n6262_0_0j6 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6262_0_0v (fun _ => activeSpan130) n6262_0_0t6
private theorem n6262_0_0j7 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t7
private theorem n6262_0_0j8 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t8
private theorem n6262_0_0j9 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6262_0_0v (by simp) n6262_0_0t9
private theorem n6262_0_0j4 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6262_valid endpointValue6263_valid endpointPass6262_4
private theorem n6262_0_0j10 : SpanFeatureComponent (atomOwner ⟨6262,by decide⟩) 130 (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) (⟨218373363,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6262_valid endpointValue6263_valid endpointPass6262_10
theorem atomReplay6262 : Numerics.SpanFeatureBounds (atomOwner ⟨6262,by decide⟩) (atomSpan ⟨6262,by decide⟩) (atomLeft ⟨6262,by decide⟩) (atomRight ⟨6262,by decide⟩) := by
  have hs : atomSpan ⟨6262,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6262,by decide⟩ = (⟨3685008671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6262,by decide⟩ = (⟨218373363,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6262_0_0j0
  · exact n6262_0_0j1
  · exact n6262_0_0j2
  · exact n6262_0_0j3
  · exact n6262_0_0j4
  · exact n6262_0_0j5
  · exact n6262_0_0j6
  · exact n6262_0_0j7
  · exact n6262_0_0j8
  · exact n6262_0_0j9
  · exact n6262_0_0j10
private theorem n6263_0_0j0 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t0
private theorem n6263_0_0j1 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t1
private theorem n6263_0_0j2 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t2
private theorem n6263_0_0j3 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t3
private theorem n6263_0_0j5 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t5
private theorem n6263_0_0j6 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6263_0_0v (fun _ => activeSpan130) n6263_0_0t6
private theorem n6263_0_0j7 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t7
private theorem n6263_0_0j8 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t8
private theorem n6263_0_0j9 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6263_0_0v (by simp) n6263_0_0t9
private theorem n6263_0_0j4 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6263_valid endpointValue6264_valid endpointPass6263_4
private theorem n6263_0_0j10 : SpanFeatureComponent (atomOwner ⟨6263,by decide⟩) 130 (⟨218373363,335544320,by decide,by decide⟩ : ℚ) (⟨460636559,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6263_valid endpointValue6264_valid endpointPass6263_10
theorem atomReplay6263 : Numerics.SpanFeatureBounds (atomOwner ⟨6263,by decide⟩) (atomSpan ⟨6263,by decide⟩) (atomLeft ⟨6263,by decide⟩) (atomRight ⟨6263,by decide⟩) := by
  have hs : atomSpan ⟨6263,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6263,by decide⟩ = (⟨218373363,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6263,by decide⟩ = (⟨460636559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6263_0_0j0
  · exact n6263_0_0j1
  · exact n6263_0_0j2
  · exact n6263_0_0j3
  · exact n6263_0_0j4
  · exact n6263_0_0j5
  · exact n6263_0_0j6
  · exact n6263_0_0j7
  · exact n6263_0_0j8
  · exact n6263_0_0j9
  · exact n6263_0_0j10
private theorem n6264_0_0j0 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t0
private theorem n6264_0_0j1 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t1
private theorem n6264_0_0j2 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t2
private theorem n6264_0_0j3 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t3
private theorem n6264_0_0j5 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t5
private theorem n6264_0_0j6 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6264_0_0v (fun _ => activeSpan130) n6264_0_0t6
private theorem n6264_0_0j7 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t7
private theorem n6264_0_0j8 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t8
private theorem n6264_0_0j9 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6264_0_0v (by simp) n6264_0_0t9
private theorem n6264_0_0j4 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6264_valid endpointValue6265_valid endpointPass6264_4
private theorem n6264_0_0j10 : SpanFeatureComponent (atomOwner ⟨6264,by decide⟩) 130 (⟨460636559,707788800,by decide,by decide⟩ : ℚ) (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6264_valid endpointValue6265_valid endpointPass6264_10
theorem atomReplay6264 : Numerics.SpanFeatureBounds (atomOwner ⟨6264,by decide⟩) (atomSpan ⟨6264,by decide⟩) (atomLeft ⟨6264,by decide⟩) (atomRight ⟨6264,by decide⟩) := by
  have hs : atomSpan ⟨6264,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6264,by decide⟩ = (⟨460636559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6264,by decide⟩ = (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6264_0_0j0
  · exact n6264_0_0j1
  · exact n6264_0_0j2
  · exact n6264_0_0j3
  · exact n6264_0_0j4
  · exact n6264_0_0j5
  · exact n6264_0_0j6
  · exact n6264_0_0j7
  · exact n6264_0_0j8
  · exact n6264_0_0j9
  · exact n6264_0_0j10
private theorem n6265_0_0j0 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t0
private theorem n6265_0_0j1 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t1
private theorem n6265_0_0j2 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t2
private theorem n6265_0_0j3 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t3
private theorem n6265_0_0j5 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t5
private theorem n6265_0_0j6 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6265_0_0v (fun _ => activeSpan130) n6265_0_0t6
private theorem n6265_0_0j7 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t7
private theorem n6265_0_0j8 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t8
private theorem n6265_0_0j9 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6265_0_0v (by simp) n6265_0_0t9
private theorem n6265_0_0j4 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6265_valid endpointValue6266_valid endpointPass6265_4
private theorem n6265_0_0j10 : SpanFeatureComponent (atomOwner ⟨6265,by decide⟩) 130 (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) (⟨136488031,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6265_valid endpointValue6266_valid endpointPass6265_10
theorem atomReplay6265 : Numerics.SpanFeatureBounds (atomOwner ⟨6265,by decide⟩) (atomSpan ⟨6265,by decide⟩) (atomLeft ⟨6265,by decide⟩) (atomRight ⟨6265,by decide⟩) := by
  have hs : atomSpan ⟨6265,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6265,by decide⟩ = (⟨1179243067,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6265,by decide⟩ = (⟨136488031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6265_0_0j0
  · exact n6265_0_0j1
  · exact n6265_0_0j2
  · exact n6265_0_0j3
  · exact n6265_0_0j4
  · exact n6265_0_0j5
  · exact n6265_0_0j6
  · exact n6265_0_0j7
  · exact n6265_0_0j8
  · exact n6265_0_0j9
  · exact n6265_0_0j10
private theorem n6266_0_0j0 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t0
private theorem n6266_0_0j1 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t1
private theorem n6266_0_0j2 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t2
private theorem n6266_0_0j3 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t3
private theorem n6266_0_0j5 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t5
private theorem n6266_0_0j6 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6266_0_0v (fun _ => activeSpan130) n6266_0_0t6
private theorem n6266_0_0j7 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t7
private theorem n6266_0_0j8 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t8
private theorem n6266_0_0j9 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6266_0_0v (by simp) n6266_0_0t9
private theorem n6266_0_0j4 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6266_valid endpointValue6267_valid endpointPass6266_4
private theorem n6266_0_0j10 : SpanFeatureComponent (atomOwner ⟨6266,by decide⟩) 130 (⟨136488031,209715200,by decide,by decide⟩ : ℚ) (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6266_valid endpointValue6267_valid endpointPass6266_10
theorem atomReplay6266 : Numerics.SpanFeatureBounds (atomOwner ⟨6266,by decide⟩) (atomSpan ⟨6266,by decide⟩) (atomLeft ⟨6266,by decide⟩) (atomRight ⟨6266,by decide⟩) := by
  have hs : atomSpan ⟨6266,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6266,by decide⟩ = (⟨136488031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6266,by decide⟩ = (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6266_0_0j0
  · exact n6266_0_0j1
  · exact n6266_0_0j2
  · exact n6266_0_0j3
  · exact n6266_0_0j4
  · exact n6266_0_0j5
  · exact n6266_0_0j6
  · exact n6266_0_0j7
  · exact n6266_0_0j8
  · exact n6266_0_0j9
  · exact n6266_0_0j10
private theorem n6267_0_0j0 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t0
private theorem n6267_0_0j1 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t1
private theorem n6267_0_0j2 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t2
private theorem n6267_0_0j3 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t3
private theorem n6267_0_0j5 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t5
private theorem n6267_0_0j6 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6267_0_0v (fun _ => activeSpan130) n6267_0_0t6
private theorem n6267_0_0j7 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t7
private theorem n6267_0_0j8 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t8
private theorem n6267_0_0j9 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6267_0_0v (by simp) n6267_0_0t9
private theorem n6267_0_0j4 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6267_valid endpointValue6268_valid endpointPass6267_4
private theorem n6267_0_0j10 : SpanFeatureComponent (atomOwner ⟨6267,by decide⟩) 130 (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) (⟨11516443,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6267_valid endpointValue6268_valid endpointPass6267_10
theorem atomReplay6267 : Numerics.SpanFeatureBounds (atomOwner ⟨6267,by decide⟩) (atomSpan ⟨6267,by decide⟩) (atomLeft ⟨6267,by decide⟩) (atomRight ⟨6267,by decide⟩) := by
  have hs : atomSpan ⟨6267,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6267,by decide⟩ = (⟨29481753833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6267,by decide⟩ = (⟨11516443,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6267_0_0j0
  · exact n6267_0_0j1
  · exact n6267_0_0j2
  · exact n6267_0_0j3
  · exact n6267_0_0j4
  · exact n6267_0_0j5
  · exact n6267_0_0j6
  · exact n6267_0_0j7
  · exact n6267_0_0j8
  · exact n6267_0_0j9
  · exact n6267_0_0j10
private theorem n6268_0_0j0 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t0
private theorem n6268_0_0j1 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t1
private theorem n6268_0_0j2 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t2
private theorem n6268_0_0j3 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t3
private theorem n6268_0_0j5 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t5
private theorem n6268_0_0j6 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6268_0_0v (fun _ => activeSpan130) n6268_0_0t6
private theorem n6268_0_0j7 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t7
private theorem n6268_0_0j8 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t8
private theorem n6268_0_0j9 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6268_0_0v (by simp) n6268_0_0t9
private theorem n6268_0_0j4 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6268_valid endpointValue6269_valid endpointPass6268_4
private theorem n6268_0_0j10 : SpanFeatureComponent (atomOwner ⟨6268,by decide⟩) 130 (⟨11516443,17694720,by decide,by decide⟩ : ℚ) (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6268_valid endpointValue6269_valid endpointPass6268_10
theorem atomReplay6268 : Numerics.SpanFeatureBounds (atomOwner ⟨6268,by decide⟩) (atomSpan ⟨6268,by decide⟩) (atomLeft ⟨6268,by decide⟩) (atomRight ⟨6268,by decide⟩) := by
  have hs : atomSpan ⟨6268,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6268,by decide⟩ = (⟨11516443,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6268,by decide⟩ = (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6268_0_0j0
  · exact n6268_0_0j1
  · exact n6268_0_0j2
  · exact n6268_0_0j3
  · exact n6268_0_0j4
  · exact n6268_0_0j5
  · exact n6268_0_0j6
  · exact n6268_0_0j7
  · exact n6268_0_0j8
  · exact n6268_0_0j9
  · exact n6268_0_0j10
private theorem n6269_0_0j0 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t0
private theorem n6269_0_0j1 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t1
private theorem n6269_0_0j2 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t2
private theorem n6269_0_0j3 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t3
private theorem n6269_0_0j5 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t5
private theorem n6269_0_0j6 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6269_0_0v (fun _ => activeSpan130) n6269_0_0t6
private theorem n6269_0_0j7 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t7
private theorem n6269_0_0j8 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t8
private theorem n6269_0_0j9 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6269_0_0v (by simp) n6269_0_0t9
private theorem n6269_0_0j4 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6269_valid endpointValue6270_valid endpointPass6269_4
private theorem n6269_0_0j10 : SpanFeatureComponent (atomOwner ⟨6269,by decide⟩) 130 (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6269_valid endpointValue6270_valid endpointPass6269_10
theorem atomReplay6269 : Numerics.SpanFeatureBounds (atomOwner ⟨6269,by decide⟩) (atomSpan ⟨6269,by decide⟩) (atomLeft ⟨6269,by decide⟩) (atomRight ⟨6269,by decide⟩) := by
  have hs : atomSpan ⟨6269,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6269,by decide⟩ = (⟨1091942053,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6269,by decide⟩ = (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6269_0_0j0
  · exact n6269_0_0j1
  · exact n6269_0_0j2
  · exact n6269_0_0j3
  · exact n6269_0_0j4
  · exact n6269_0_0j5
  · exact n6269_0_0j6
  · exact n6269_0_0j7
  · exact n6269_0_0j8
  · exact n6269_0_0j9
  · exact n6269_0_0j10
private theorem n6270_0_0j0 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t0
private theorem n6270_0_0j1 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t1
private theorem n6270_0_0j2 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t2
private theorem n6270_0_0j3 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t3
private theorem n6270_0_0j5 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t5
private theorem n6270_0_0j6 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6270_0_0v (fun _ => activeSpan130) n6270_0_0t6
private theorem n6270_0_0j7 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t7
private theorem n6270_0_0j8 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t8
private theorem n6270_0_0j9 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6270_0_0v (by simp) n6270_0_0t9
private theorem n6270_0_0j4 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6270_valid endpointValue6271_valid endpointPass6270_4
private theorem n6270_0_0j10 : SpanFeatureComponent (atomOwner ⟨6270,by decide⟩) 130 (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6270_valid endpointValue6271_valid endpointPass6270_10
theorem atomReplay6270 : Numerics.SpanFeatureBounds (atomOwner ⟨6270,by decide⟩) (atomSpan ⟨6270,by decide⟩) (atomLeft ⟨6270,by decide⟩) (atomRight ⟨6270,by decide⟩) := by
  have hs : atomSpan ⟨6270,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6270,by decide⟩ = (⟨737069447,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6270,by decide⟩ = (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6270_0_0j0
  · exact n6270_0_0j1
  · exact n6270_0_0j2
  · exact n6270_0_0j3
  · exact n6270_0_0j4
  · exact n6270_0_0j5
  · exact n6270_0_0j6
  · exact n6270_0_0j7
  · exact n6270_0_0j8
  · exact n6270_0_0j9
  · exact n6270_0_0j10
private theorem n6271_0_0j0 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t0
private theorem n6271_0_0j1 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t1
private theorem n6271_0_0j2 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t2
private theorem n6271_0_0j3 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t3
private theorem n6271_0_0j5 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t5
private theorem n6271_0_0j6 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6271_0_0v (fun _ => activeSpan130) n6271_0_0t6
private theorem n6271_0_0j7 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t7
private theorem n6271_0_0j8 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t8
private theorem n6271_0_0j9 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6271_0_0v (by simp) n6271_0_0t9
private theorem n6271_0_0j4 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6271_valid endpointValue6272_valid endpointPass6271_4
private theorem n6271_0_0j10 : SpanFeatureComponent (atomOwner ⟨6271,by decide⟩) 130 (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) (⟨17062191,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6271_valid endpointValue6272_valid endpointPass6271_10
theorem atomReplay6271 : Numerics.SpanFeatureBounds (atomOwner ⟨6271,by decide⟩) (atomSpan ⟨6271,by decide⟩) (atomLeft ⟨6271,by decide⟩) (atomRight ⟨6271,by decide⟩) := by
  have hs : atomSpan ⟨6271,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6271,by decide⟩ = (⟨29483121421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6271,by decide⟩ = (⟨17062191,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6271_0_0j0
  · exact n6271_0_0j1
  · exact n6271_0_0j2
  · exact n6271_0_0j3
  · exact n6271_0_0j4
  · exact n6271_0_0j5
  · exact n6271_0_0j6
  · exact n6271_0_0j7
  · exact n6271_0_0j8
  · exact n6271_0_0j9
  · exact n6271_0_0j10

theorem replayPart195 : CoversIndices AtomReplayed 6240 6272 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6240 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6240
  · intro h
    exact atomReplay6241
  · intro h
    exact atomReplay6242
  · intro h
    exact atomReplay6243
  · intro h
    exact atomReplay6244
  · intro h
    exact atomReplay6245
  · intro h
    exact atomReplay6246
  · intro h
    exact atomReplay6247
  · intro h
    exact atomReplay6248
  · intro h
    exact atomReplay6249
  · intro h
    exact atomReplay6250
  · intro h
    exact atomReplay6251
  · intro h
    exact atomReplay6252
  · intro h
    exact atomReplay6253
  · intro h
    exact atomReplay6254
  · intro h
    exact atomReplay6255
  · intro h
    exact atomReplay6256
  · intro h
    exact atomReplay6257
  · intro h
    exact atomReplay6258
  · intro h
    exact atomReplay6259
  · intro h
    exact atomReplay6260
  · intro h
    exact atomReplay6261
  · intro h
    exact atomReplay6262
  · intro h
    exact atomReplay6263
  · intro h
    exact atomReplay6264
  · intro h
    exact atomReplay6265
  · intro h
    exact atomReplay6266
  · intro h
    exact atomReplay6267
  · intro h
    exact atomReplay6268
  · intro h
    exact atomReplay6269
  · intro h
    exact atomReplay6270
  · intro h
    exact atomReplay6271
end Frankl.CertificateFeature
