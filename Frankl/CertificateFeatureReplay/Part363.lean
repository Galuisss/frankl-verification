import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part363
import Frankl.CertificateFeatureReplay.Part361
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11616_0_0j0 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t0
private theorem n11616_0_0j1 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t1
private theorem n11616_0_0j2 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t2
private theorem n11616_0_0j3 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t3
private theorem n11616_0_0j5 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t5
private theorem n11616_0_0j6 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11616_0_0v (fun _ => activeSpan139) n11616_0_0t6
private theorem n11616_0_0j7 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t7
private theorem n11616_0_0j8 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t8
private theorem n11616_0_0j9 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11616_0_0v (by simp) n11616_0_0t9
private theorem n11616_0_0j4 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11616_valid endpointValue11617_valid endpointPass11616_4
private theorem n11616_0_0j10 : SpanFeatureComponent (atomOwner ⟨11616,by decide⟩) 139 (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) (⟨1889,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11616_valid endpointValue11617_valid endpointPass11616_10
theorem atomReplay11616 : Numerics.SpanFeatureBounds (atomOwner ⟨11616,by decide⟩) (atomSpan ⟨11616,by decide⟩) (atomLeft ⟨11616,by decide⟩) (atomRight ⟨11616,by decide⟩) := by
  have hs : atomSpan ⟨11616,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11616,by decide⟩ = (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11616,by decide⟩ = (⟨1889,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11616_0_0j0
  · exact n11616_0_0j1
  · exact n11616_0_0j2
  · exact n11616_0_0j3
  · exact n11616_0_0j4
  · exact n11616_0_0j5
  · exact n11616_0_0j6
  · exact n11616_0_0j7
  · exact n11616_0_0j8
  · exact n11616_0_0j9
  · exact n11616_0_0j10
private theorem n11617_0_0j0 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t0
private theorem n11617_0_0j1 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t1
private theorem n11617_0_0j2 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t2
private theorem n11617_0_0j3 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t3
private theorem n11617_0_0j5 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t5
private theorem n11617_0_0j6 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11617_0_0v (fun _ => activeSpan139) n11617_0_0t6
private theorem n11617_0_0j7 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t7
private theorem n11617_0_0j8 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t8
private theorem n11617_0_0j9 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11617_0_0v (by simp) n11617_0_0t9
private theorem n11617_0_0j4 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11617_valid endpointValue11618_valid endpointPass11617_4
private theorem n11617_0_0j10 : SpanFeatureComponent (atomOwner ⟨11617,by decide⟩) 139 (⟨1889,2700,by decide,by decide⟩ : ℚ) (⟨146725229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11617_valid endpointValue11618_valid endpointPass11617_10
theorem atomReplay11617 : Numerics.SpanFeatureBounds (atomOwner ⟨11617,by decide⟩) (atomSpan ⟨11617,by decide⟩) (atomLeft ⟨11617,by decide⟩) (atomRight ⟨11617,by decide⟩) := by
  have hs : atomSpan ⟨11617,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11617,by decide⟩ = (⟨1889,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11617,by decide⟩ = (⟨146725229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11617_0_0j0
  · exact n11617_0_0j1
  · exact n11617_0_0j2
  · exact n11617_0_0j3
  · exact n11617_0_0j4
  · exact n11617_0_0j5
  · exact n11617_0_0j6
  · exact n11617_0_0j7
  · exact n11617_0_0j8
  · exact n11617_0_0j9
  · exact n11617_0_0j10
private theorem n11618_0_0j0 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t0
private theorem n11618_0_0j1 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t1
private theorem n11618_0_0j2 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t2
private theorem n11618_0_0j3 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t3
private theorem n11618_0_0j5 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t5
private theorem n11618_0_0j6 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11618_0_0v (fun _ => activeSpan139) n11618_0_0t6
private theorem n11618_0_0j7 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t7
private theorem n11618_0_0j8 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t8
private theorem n11618_0_0j9 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11618_0_0v (by simp) n11618_0_0t9
private theorem n11618_0_0j4 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11618_valid endpointValue11619_valid endpointPass11618_4
private theorem n11618_0_0j10 : SpanFeatureComponent (atomOwner ⟨11618,by decide⟩) 139 (⟨146725229,209715200,by decide,by decide⟩ : ℚ) (⟨495205183,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11618_valid endpointValue11619_valid endpointPass11618_10
theorem atomReplay11618 : Numerics.SpanFeatureBounds (atomOwner ⟨11618,by decide⟩) (atomSpan ⟨11618,by decide⟩) (atomLeft ⟨11618,by decide⟩) (atomRight ⟨11618,by decide⟩) := by
  have hs : atomSpan ⟨11618,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11618,by decide⟩ = (⟨146725229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11618,by decide⟩ = (⟨495205183,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11618_0_0j0
  · exact n11618_0_0j1
  · exact n11618_0_0j2
  · exact n11618_0_0j3
  · exact n11618_0_0j4
  · exact n11618_0_0j5
  · exact n11618_0_0j6
  · exact n11618_0_0j7
  · exact n11618_0_0j8
  · exact n11618_0_0j9
  · exact n11618_0_0j10
private theorem n11619_0_0j0 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t0
private theorem n11619_0_0j1 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t1
private theorem n11619_0_0j2 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t2
private theorem n11619_0_0j3 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t3
private theorem n11619_0_0j5 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t5
private theorem n11619_0_0j6 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11619_0_0v (fun _ => activeSpan139) n11619_0_0t6
private theorem n11619_0_0j7 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t7
private theorem n11619_0_0j8 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t8
private theorem n11619_0_0j9 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11619_0_0v (by simp) n11619_0_0t9
private theorem n11619_0_0j4 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11619_valid endpointValue11620_valid endpointPass11619_4
private theorem n11619_0_0j10 : SpanFeatureComponent (atomOwner ⟨11619,by decide⟩) 139 (⟨495205183,707788800,by decide,by decide⟩ : ℚ) (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11619_valid endpointValue11620_valid endpointPass11619_10
theorem atomReplay11619 : Numerics.SpanFeatureBounds (atomOwner ⟨11619,by decide⟩) (atomSpan ⟨11619,by decide⟩) (atomLeft ⟨11619,by decide⟩) (atomRight ⟨11619,by decide⟩) := by
  have hs : atomSpan ⟨11619,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11619,by decide⟩ = (⟨495205183,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11619,by decide⟩ = (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11619_0_0j0
  · exact n11619_0_0j1
  · exact n11619_0_0j2
  · exact n11619_0_0j3
  · exact n11619_0_0j4
  · exact n11619_0_0j5
  · exact n11619_0_0j6
  · exact n11619_0_0j7
  · exact n11619_0_0j8
  · exact n11619_0_0j9
  · exact n11619_0_0j10
private theorem n11620_0_0j0 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t0
private theorem n11620_0_0j1 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t1
private theorem n11620_0_0j2 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t2
private theorem n11620_0_0j3 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t3
private theorem n11620_0_0j5 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t5
private theorem n11620_0_0j6 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11620_0_0v (fun _ => activeSpan139) n11620_0_0t6
private theorem n11620_0_0j7 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t7
private theorem n11620_0_0j8 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t8
private theorem n11620_0_0j9 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11620_0_0v (by simp) n11620_0_0t9
private theorem n11620_0_0j4 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11620_valid endpointValue11621_valid endpointPass11620_4
private theorem n11620_0_0j10 : SpanFeatureComponent (atomOwner ⟨11620,by decide⟩) 139 (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) (⟨458537,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11620_valid endpointValue11621_valid endpointPass11620_10
theorem atomReplay11620 : Numerics.SpanFeatureBounds (atomOwner ⟨11620,by decide⟩) (atomSpan ⟨11620,by decide⟩) (atomLeft ⟨11620,by decide⟩) (atomRight ⟨11620,by decide⟩) := by
  have hs : atomSpan ⟨11620,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11620,by decide⟩ = (⟨792340193,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11620,by decide⟩ = (⟨458537,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11620_0_0j0
  · exact n11620_0_0j1
  · exact n11620_0_0j2
  · exact n11620_0_0j3
  · exact n11620_0_0j4
  · exact n11620_0_0j5
  · exact n11620_0_0j6
  · exact n11620_0_0j7
  · exact n11620_0_0j8
  · exact n11620_0_0j9
  · exact n11620_0_0j10
private theorem n11621_0_0j0 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t0
private theorem n11621_0_0j1 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t1
private theorem n11621_0_0j2 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t2
private theorem n11621_0_0j3 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t3
private theorem n11621_0_0j5 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t5
private theorem n11621_0_0j6 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11621_0_0v (fun _ => activeSpan139) n11621_0_0t6
private theorem n11621_0_0j7 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t7
private theorem n11621_0_0j8 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t8
private theorem n11621_0_0j9 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11621_0_0v (by simp) n11621_0_0t9
private theorem n11621_0_0j4 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11621_valid endpointValue11622_valid endpointPass11621_4
private theorem n11621_0_0j10 : SpanFeatureComponent (atomOwner ⟨11621,by decide⟩) 139 (⟨458537,655360,by decide,by decide⟩ : ℚ) (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11621_valid endpointValue11622_valid endpointPass11621_10
theorem atomReplay11621 : Numerics.SpanFeatureBounds (atomOwner ⟨11621,by decide⟩) (atomSpan ⟨11621,by decide⟩) (atomLeft ⟨11621,by decide⟩) (atomRight ⟨11621,by decide⟩) := by
  have hs : atomSpan ⟨11621,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11621,by decide⟩ = (⟨458537,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11621,by decide⟩ = (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11621_0_0j0
  · exact n11621_0_0j1
  · exact n11621_0_0j2
  · exact n11621_0_0j3
  · exact n11621_0_0j4
  · exact n11621_0_0j5
  · exact n11621_0_0j6
  · exact n11621_0_0j7
  · exact n11621_0_0j8
  · exact n11621_0_0j9
  · exact n11621_0_0j10
private theorem n11622_0_0j0 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t0
private theorem n11622_0_0j1 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t1
private theorem n11622_0_0j2 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t2
private theorem n11622_0_0j3 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t3
private theorem n11622_0_0j5 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t5
private theorem n11622_0_0j6 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11622_0_0v (fun _ => activeSpan139) n11622_0_0t6
private theorem n11622_0_0j7 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t7
private theorem n11622_0_0j8 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t8
private theorem n11622_0_0j9 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11622_0_0v (by simp) n11622_0_0t9
private theorem n11622_0_0j4 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11622_valid endpointValue11623_valid endpointPass11622_4
private theorem n11622_0_0j10 : SpanFeatureComponent (atomOwner ⟨11622,by decide⟩) 139 (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) (⟨495234341,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11622_valid endpointValue11623_valid endpointPass11622_10
theorem atomReplay11622 : Numerics.SpanFeatureBounds (atomOwner ⟨11622,by decide⟩) (atomSpan ⟨11622,by decide⟩) (atomLeft ⟨11622,by decide⟩) (atomRight ⟨11622,by decide⟩) := by
  have hs : atomSpan ⟨11622,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11622,by decide⟩ = (⟨3961817603,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11622,by decide⟩ = (⟨495234341,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11622_0_0j0
  · exact n11622_0_0j1
  · exact n11622_0_0j2
  · exact n11622_0_0j3
  · exact n11622_0_0j4
  · exact n11622_0_0j5
  · exact n11622_0_0j6
  · exact n11622_0_0j7
  · exact n11622_0_0j8
  · exact n11622_0_0j9
  · exact n11622_0_0j10
private theorem n11623_0_0j0 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t0
private theorem n11623_0_0j1 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t1
private theorem n11623_0_0j2 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t2
private theorem n11623_0_0j3 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t3
private theorem n11623_0_0j5 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t5
private theorem n11623_0_0j6 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11623_0_0v (fun _ => activeSpan139) n11623_0_0t6
private theorem n11623_0_0j7 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t7
private theorem n11623_0_0j8 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t8
private theorem n11623_0_0j9 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11623_0_0v (by simp) n11623_0_0t9
private theorem n11623_0_0j4 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11623_valid endpointValue11624_valid endpointPass11623_4
private theorem n11623_0_0j10 : SpanFeatureComponent (atomOwner ⟨11623,by decide⟩) 139 (⟨495234341,707788800,by decide,by decide⟩ : ℚ) (⟨146738187,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11623_valid endpointValue11624_valid endpointPass11623_10
theorem atomReplay11623 : Numerics.SpanFeatureBounds (atomOwner ⟨11623,by decide⟩) (atomSpan ⟨11623,by decide⟩) (atomLeft ⟨11623,by decide⟩) (atomRight ⟨11623,by decide⟩) := by
  have hs : atomSpan ⟨11623,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11623,by decide⟩ = (⟨495234341,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11623,by decide⟩ = (⟨146738187,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11623_0_0j0
  · exact n11623_0_0j1
  · exact n11623_0_0j2
  · exact n11623_0_0j3
  · exact n11623_0_0j4
  · exact n11623_0_0j5
  · exact n11623_0_0j6
  · exact n11623_0_0j7
  · exact n11623_0_0j8
  · exact n11623_0_0j9
  · exact n11623_0_0j10
private theorem n11624_0_0j0 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t0
private theorem n11624_0_0j1 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t1
private theorem n11624_0_0j2 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t2
private theorem n11624_0_0j3 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t3
private theorem n11624_0_0j5 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t5
private theorem n11624_0_0j6 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11624_0_0v (fun _ => activeSpan139) n11624_0_0t6
private theorem n11624_0_0j7 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t7
private theorem n11624_0_0j8 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t8
private theorem n11624_0_0j9 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11624_0_0v (by simp) n11624_0_0t9
private theorem n11624_0_0j4 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11624_valid endpointValue11625_valid endpointPass11624_4
private theorem n11624_0_0j10 : SpanFeatureComponent (atomOwner ⟨11624,by decide⟩) 139 (⟨146738187,209715200,by decide,by decide⟩ : ℚ) (⟨1547651,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11624_valid endpointValue11625_valid endpointPass11624_10
theorem atomReplay11624 : Numerics.SpanFeatureBounds (atomOwner ⟨11624,by decide⟩) (atomSpan ⟨11624,by decide⟩) (atomLeft ⟨11624,by decide⟩) (atomRight ⟨11624,by decide⟩) := by
  have hs : atomSpan ⟨11624,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11624,by decide⟩ = (⟨146738187,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11624,by decide⟩ = (⟨1547651,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11624_0_0j0
  · exact n11624_0_0j1
  · exact n11624_0_0j2
  · exact n11624_0_0j3
  · exact n11624_0_0j4
  · exact n11624_0_0j5
  · exact n11624_0_0j6
  · exact n11624_0_0j7
  · exact n11624_0_0j8
  · exact n11624_0_0j9
  · exact n11624_0_0j10
private theorem n11625_0_0j0 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t0
private theorem n11625_0_0j1 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t1
private theorem n11625_0_0j2 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t2
private theorem n11625_0_0j3 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t3
private theorem n11625_0_0j5 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t5
private theorem n11625_0_0j6 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11625_0_0v (fun _ => activeSpan139) n11625_0_0t6
private theorem n11625_0_0j7 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t7
private theorem n11625_0_0j8 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t8
private theorem n11625_0_0j9 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11625_0_0v (by simp) n11625_0_0t9
private theorem n11625_0_0j4 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11625_valid endpointValue11626_valid endpointPass11625_4
private theorem n11625_0_0j10 : SpanFeatureComponent (atomOwner ⟨11625,by decide⟩) 139 (⟨1547651,2211840,by decide,by decide⟩ : ℚ) (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11625_valid endpointValue11626_valid endpointPass11625_10
theorem atomReplay11625 : Numerics.SpanFeatureBounds (atomOwner ⟨11625,by decide⟩) (atomSpan ⟨11625,by decide⟩) (atomLeft ⟨11625,by decide⟩) (atomRight ⟨11625,by decide⟩) := by
  have hs : atomSpan ⟨11625,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11625,by decide⟩ = (⟨1547651,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11625,by decide⟩ = (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11625_0_0j0
  · exact n11625_0_0j1
  · exact n11625_0_0j2
  · exact n11625_0_0j3
  · exact n11625_0_0j4
  · exact n11625_0_0j5
  · exact n11625_0_0j6
  · exact n11625_0_0j7
  · exact n11625_0_0j8
  · exact n11625_0_0j9
  · exact n11625_0_0j10
private theorem n11626_0_0j0 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t0
private theorem n11626_0_0j1 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t1
private theorem n11626_0_0j2 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t2
private theorem n11626_0_0j3 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t3
private theorem n11626_0_0j5 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t5
private theorem n11626_0_0j6 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11626_0_0v (fun _ => activeSpan139) n11626_0_0t6
private theorem n11626_0_0j7 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t7
private theorem n11626_0_0j8 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t8
private theorem n11626_0_0j9 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11626_0_0v (by simp) n11626_0_0t9
private theorem n11626_0_0j4 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11626_valid endpointValue11627_valid endpointPass11626_4
private theorem n11626_0_0j10 : SpanFeatureComponent (atomOwner ⟨11626,by decide⟩) 139 (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) (⟨18343033,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11626_valid endpointValue11627_valid endpointPass11626_10
theorem atomReplay11626 : Numerics.SpanFeatureBounds (atomOwner ⟨11626,by decide⟩) (atomSpan ⟨11626,by decide⟩) (atomLeft ⟨11626,by decide⟩) (atomRight ⟨11626,by decide⟩) := by
  have hs : atomSpan ⟨11626,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11626,by decide⟩ = (⟨792408251,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11626,by decide⟩ = (⟨18343033,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11626_0_0j0
  · exact n11626_0_0j1
  · exact n11626_0_0j2
  · exact n11626_0_0j3
  · exact n11626_0_0j4
  · exact n11626_0_0j5
  · exact n11626_0_0j6
  · exact n11626_0_0j7
  · exact n11626_0_0j8
  · exact n11626_0_0j9
  · exact n11626_0_0j10
private theorem n11627_0_0j0 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t0
private theorem n11627_0_0j1 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t1
private theorem n11627_0_0j2 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t2
private theorem n11627_0_0j3 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t3
private theorem n11627_0_0j5 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t5
private theorem n11627_0_0j6 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11627_0_0v (fun _ => activeSpan139) n11627_0_0t6
private theorem n11627_0_0j7 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t7
private theorem n11627_0_0j8 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t8
private theorem n11627_0_0j9 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11627_0_0v (by simp) n11627_0_0t9
private theorem n11627_0_0j4 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11627_valid endpointValue11628_valid endpointPass11627_4
private theorem n11627_0_0j10 : SpanFeatureComponent (atomOwner ⟨11627,by decide⟩) 139 (⟨18343033,26214400,by decide,by decide⟩ : ℚ) (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11627_valid endpointValue11628_valid endpointPass11627_10
theorem atomReplay11627 : Numerics.SpanFeatureBounds (atomOwner ⟨11627,by decide⟩) (atomSpan ⟨11627,by decide⟩) (atomLeft ⟨11627,by decide⟩) (atomRight ⟨11627,by decide⟩) := by
  have hs : atomSpan ⟨11627,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11627,by decide⟩ = (⟨18343033,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11627,by decide⟩ = (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11627_0_0j0
  · exact n11627_0_0j1
  · exact n11627_0_0j2
  · exact n11627_0_0j3
  · exact n11627_0_0j4
  · exact n11627_0_0j5
  · exact n11627_0_0j6
  · exact n11627_0_0j7
  · exact n11627_0_0j8
  · exact n11627_0_0j9
  · exact n11627_0_0j10
private theorem n11628_0_0j0 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t0
private theorem n11628_0_0j1 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t1
private theorem n11628_0_0j2 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t2
private theorem n11628_0_0j3 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t3
private theorem n11628_0_0j5 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t5
private theorem n11628_0_0j6 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11628_0_0v (fun _ => activeSpan139) n11628_0_0t6
private theorem n11628_0_0j7 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t7
private theorem n11628_0_0j8 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t8
private theorem n11628_0_0j9 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11628_0_0v (by simp) n11628_0_0t9
private theorem n11628_0_0j4 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11628_valid endpointValue11629_valid endpointPass11628_4
private theorem n11628_0_0j10 : SpanFeatureComponent (atomOwner ⟨11628,by decide⟩) 139 (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) (⟨61909381,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11628_valid endpointValue11629_valid endpointPass11628_10
theorem atomReplay11628 : Numerics.SpanFeatureBounds (atomOwner ⟨11628,by decide⟩) (atomSpan ⟨11628,by decide⟩) (atomLeft ⟨11628,by decide⟩) (atomRight ⟨11628,by decide⟩) := by
  have hs : atomSpan ⟨11628,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11628,by decide⟩ = (⟨3962148173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11628,by decide⟩ = (⟨61909381,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11628_0_0j0
  · exact n11628_0_0j1
  · exact n11628_0_0j2
  · exact n11628_0_0j3
  · exact n11628_0_0j4
  · exact n11628_0_0j5
  · exact n11628_0_0j6
  · exact n11628_0_0j7
  · exact n11628_0_0j8
  · exact n11628_0_0j9
  · exact n11628_0_0j10
private theorem n11629_0_0j0 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t0
private theorem n11629_0_0j1 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t1
private theorem n11629_0_0j2 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t2
private theorem n11629_0_0j3 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t3
private theorem n11629_0_0j5 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t5
private theorem n11629_0_0j6 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11629_0_0v (fun _ => activeSpan139) n11629_0_0t6
private theorem n11629_0_0j7 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t7
private theorem n11629_0_0j8 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t8
private theorem n11629_0_0j9 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11629_0_0v (by simp) n11629_0_0t9
private theorem n11629_0_0j4 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11629_valid endpointValue11630_valid endpointPass11629_4
private theorem n11629_0_0j10 : SpanFeatureComponent (atomOwner ⟨11629,by decide⟩) 139 (⟨61909381,88473600,by decide,by decide⟩ : ℚ) (⟨29350013,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11629_valid endpointValue11630_valid endpointPass11629_10
theorem atomReplay11629 : Numerics.SpanFeatureBounds (atomOwner ⟨11629,by decide⟩) (atomSpan ⟨11629,by decide⟩) (atomLeft ⟨11629,by decide⟩) (atomRight ⟨11629,by decide⟩) := by
  have hs : atomSpan ⟨11629,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11629,by decide⟩ = (⟨61909381,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11629,by decide⟩ = (⟨29350013,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11629_0_0j0
  · exact n11629_0_0j1
  · exact n11629_0_0j2
  · exact n11629_0_0j3
  · exact n11629_0_0j4
  · exact n11629_0_0j5
  · exact n11629_0_0j6
  · exact n11629_0_0j7
  · exact n11629_0_0j8
  · exact n11629_0_0j9
  · exact n11629_0_0j10
private theorem n11630_0_0j0 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t0
private theorem n11630_0_0j1 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t1
private theorem n11630_0_0j2 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t2
private theorem n11630_0_0j3 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t3
private theorem n11630_0_0j5 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t5
private theorem n11630_0_0j6 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11630_0_0v (fun _ => activeSpan139) n11630_0_0t6
private theorem n11630_0_0j7 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t7
private theorem n11630_0_0j8 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t8
private theorem n11630_0_0j9 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11630_0_0v (by simp) n11630_0_0t9
private theorem n11630_0_0j4 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11630_valid endpointValue11631_valid endpointPass11630_4
private theorem n11630_0_0j10 : SpanFeatureComponent (atomOwner ⟨11630,by decide⟩) 139 (⟨29350013,41943040,by decide,by decide⟩ : ℚ) (⟨99057557,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11630_valid endpointValue11631_valid endpointPass11630_10
theorem atomReplay11630 : Numerics.SpanFeatureBounds (atomOwner ⟨11630,by decide⟩) (atomSpan ⟨11630,by decide⟩) (atomLeft ⟨11630,by decide⟩) (atomRight ⟨11630,by decide⟩) := by
  have hs : atomSpan ⟨11630,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11630,by decide⟩ = (⟨29350013,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11630,by decide⟩ = (⟨99057557,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11630_0_0j0
  · exact n11630_0_0j1
  · exact n11630_0_0j2
  · exact n11630_0_0j3
  · exact n11630_0_0j4
  · exact n11630_0_0j5
  · exact n11630_0_0j6
  · exact n11630_0_0j7
  · exact n11630_0_0j8
  · exact n11630_0_0j9
  · exact n11630_0_0j10
private theorem n11631_0_0j0 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t0
private theorem n11631_0_0j1 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t1
private theorem n11631_0_0j2 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t2
private theorem n11631_0_0j3 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t3
private theorem n11631_0_0j5 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t5
private theorem n11631_0_0j6 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11631_0_0v (fun _ => activeSpan139) n11631_0_0t6
private theorem n11631_0_0j7 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t7
private theorem n11631_0_0j8 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t8
private theorem n11631_0_0j9 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11631_0_0v (by simp) n11631_0_0t9
private theorem n11631_0_0j4 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11631_valid endpointValue11632_valid endpointPass11631_4
private theorem n11631_0_0j10 : SpanFeatureComponent (atomOwner ⟨11631,by decide⟩) 139 (⟨99057557,141557760,by decide,by decide⟩ : ℚ) (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11631_valid endpointValue11632_valid endpointPass11631_10
theorem atomReplay11631 : Numerics.SpanFeatureBounds (atomOwner ⟨11631,by decide⟩) (atomSpan ⟨11631,by decide⟩) (atomLeft ⟨11631,by decide⟩) (atomRight ⟨11631,by decide⟩) := by
  have hs : atomSpan ⟨11631,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11631,by decide⟩ = (⟨99057557,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11631,by decide⟩ = (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11631_0_0j0
  · exact n11631_0_0j1
  · exact n11631_0_0j2
  · exact n11631_0_0j3
  · exact n11631_0_0j4
  · exact n11631_0_0j5
  · exact n11631_0_0j6
  · exact n11631_0_0j7
  · exact n11631_0_0j8
  · exact n11631_0_0j9
  · exact n11631_0_0j10
private theorem n11632_0_0j0 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t0
private theorem n11632_0_0j1 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t1
private theorem n11632_0_0j2 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t2
private theorem n11632_0_0j3 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t3
private theorem n11632_0_0j5 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t5
private theorem n11632_0_0j6 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11632_0_0v (fun _ => activeSpan139) n11632_0_0t6
private theorem n11632_0_0j7 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t7
private theorem n11632_0_0j8 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t8
private theorem n11632_0_0j9 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11632_0_0v (by simp) n11632_0_0t9
private theorem n11632_0_0j4 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11632_valid endpointValue11633_valid endpointPass11632_4
private theorem n11632_0_0j10 : SpanFeatureComponent (atomOwner ⟨11632,by decide⟩) 139 (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) (⟨35829,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11632_valid endpointValue11633_valid endpointPass11632_10
theorem atomReplay11632 : Numerics.SpanFeatureBounds (atomOwner ⟨11632,by decide⟩) (atomSpan ⟨11632,by decide⟩) (atomLeft ⟨11632,by decide⟩) (atomRight ⟨11632,by decide⟩) := by
  have hs : atomSpan ⟨11632,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11632,by decide⟩ = (⟨3962351953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11632,by decide⟩ = (⟨35829,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11632_0_0j0
  · exact n11632_0_0j1
  · exact n11632_0_0j2
  · exact n11632_0_0j3
  · exact n11632_0_0j4
  · exact n11632_0_0j5
  · exact n11632_0_0j6
  · exact n11632_0_0j7
  · exact n11632_0_0j8
  · exact n11632_0_0j9
  · exact n11632_0_0j10
private theorem n11633_0_0j0 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t0
private theorem n11633_0_0j1 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t1
private theorem n11633_0_0j2 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t2
private theorem n11633_0_0j3 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t3
private theorem n11633_0_0j5 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t5
private theorem n11633_0_0j6 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11633_0_0v (fun _ => activeSpan139) n11633_0_0t6
private theorem n11633_0_0j7 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t7
private theorem n11633_0_0j8 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t8
private theorem n11633_0_0j9 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11633_0_0v (by simp) n11633_0_0t9
private theorem n11633_0_0j4 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11633_valid endpointValue11634_valid endpointPass11633_4
private theorem n11633_0_0j10 : SpanFeatureComponent (atomOwner ⟨11633,by decide⟩) 139 (⟨35829,51200,by decide,by decide⟩ : ℚ) (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11633_valid endpointValue11634_valid endpointPass11633_10
theorem atomReplay11633 : Numerics.SpanFeatureBounds (atomOwner ⟨11633,by decide⟩) (atomSpan ⟨11633,by decide⟩) (atomLeft ⟨11633,by decide⟩) (atomRight ⟨11633,by decide⟩) := by
  have hs : atomSpan ⟨11633,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11633,by decide⟩ = (⟨35829,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11633,by decide⟩ = (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11633_0_0j0
  · exact n11633_0_0j1
  · exact n11633_0_0j2
  · exact n11633_0_0j3
  · exact n11633_0_0j4
  · exact n11633_0_0j5
  · exact n11633_0_0j6
  · exact n11633_0_0j7
  · exact n11633_0_0j8
  · exact n11633_0_0j9
  · exact n11633_0_0j10
private theorem n11634_0_0j0 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t0
private theorem n11634_0_0j1 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t1
private theorem n11634_0_0j2 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t2
private theorem n11634_0_0j3 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t3
private theorem n11634_0_0j5 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t5
private theorem n11634_0_0j6 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11634_0_0v (fun _ => activeSpan139) n11634_0_0t6
private theorem n11634_0_0j7 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t7
private theorem n11634_0_0j8 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t8
private theorem n11634_0_0j9 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11634_0_0v (by simp) n11634_0_0t9
private theorem n11634_0_0j4 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11634_valid endpointValue11635_valid endpointPass11634_4
private theorem n11634_0_0j10 : SpanFeatureComponent (atomOwner ⟨11634,by decide⟩) 139 (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) (⟨19812479,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11634_valid endpointValue11635_valid endpointPass11634_10
theorem atomReplay11634 : Numerics.SpanFeatureBounds (atomOwner ⟨11634,by decide⟩) (atomSpan ⟨11634,by decide⟩) (atomLeft ⟨11634,by decide⟩) (atomRight ⟨11634,by decide⟩) := by
  have hs : atomSpan ⟨11634,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11634,by decide⟩ = (⟨3962448719,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11634,by decide⟩ = (⟨19812479,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11634_0_0j0
  · exact n11634_0_0j1
  · exact n11634_0_0j2
  · exact n11634_0_0j3
  · exact n11634_0_0j4
  · exact n11634_0_0j5
  · exact n11634_0_0j6
  · exact n11634_0_0j7
  · exact n11634_0_0j8
  · exact n11634_0_0j9
  · exact n11634_0_0j10
private theorem n11635_0_0j0 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t0
private theorem n11635_0_0j1 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t1
private theorem n11635_0_0j2 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t2
private theorem n11635_0_0j3 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t3
private theorem n11635_0_0j5 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t5
private theorem n11635_0_0j6 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11635_0_0v (fun _ => activeSpan139) n11635_0_0t6
private theorem n11635_0_0j7 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t7
private theorem n11635_0_0j8 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t8
private theorem n11635_0_0j9 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11635_0_0v (by simp) n11635_0_0t9
private theorem n11635_0_0j4 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11635_valid endpointValue11636_valid endpointPass11635_4
private theorem n11635_0_0j10 : SpanFeatureComponent (atomOwner ⟨11635,by decide⟩) 139 (⟨19812479,28311552,by decide,by decide⟩ : ℚ) (⟨29352163,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11635_valid endpointValue11636_valid endpointPass11635_10
theorem atomReplay11635 : Numerics.SpanFeatureBounds (atomOwner ⟨11635,by decide⟩) (atomSpan ⟨11635,by decide⟩) (atomLeft ⟨11635,by decide⟩) (atomRight ⟨11635,by decide⟩) := by
  have hs : atomSpan ⟨11635,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11635,by decide⟩ = (⟨19812479,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11635,by decide⟩ = (⟨29352163,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11635_0_0j0
  · exact n11635_0_0j1
  · exact n11635_0_0j2
  · exact n11635_0_0j3
  · exact n11635_0_0j4
  · exact n11635_0_0j5
  · exact n11635_0_0j6
  · exact n11635_0_0j7
  · exact n11635_0_0j8
  · exact n11635_0_0j9
  · exact n11635_0_0j10
private theorem n11636_0_0j0 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t0
private theorem n11636_0_0j1 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t1
private theorem n11636_0_0j2 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t2
private theorem n11636_0_0j3 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t3
private theorem n11636_0_0j5 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t5
private theorem n11636_0_0j6 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11636_0_0v (fun _ => activeSpan139) n11636_0_0t6
private theorem n11636_0_0j7 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t7
private theorem n11636_0_0j8 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t8
private theorem n11636_0_0j9 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11636_0_0v (by simp) n11636_0_0t9
private theorem n11636_0_0j4 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11636_valid endpointValue11637_valid endpointPass11636_4
private theorem n11636_0_0j10 : SpanFeatureComponent (atomOwner ⟨11636,by decide⟩) 139 (⟨29352163,41943040,by decide,by decide⟩ : ℚ) (⟨61915427,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11636_valid endpointValue11637_valid endpointPass11636_10
theorem atomReplay11636 : Numerics.SpanFeatureBounds (atomOwner ⟨11636,by decide⟩) (atomSpan ⟨11636,by decide⟩) (atomLeft ⟨11636,by decide⟩) (atomRight ⟨11636,by decide⟩) := by
  have hs : atomSpan ⟨11636,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11636,by decide⟩ = (⟨29352163,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11636,by decide⟩ = (⟨61915427,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11636_0_0j0
  · exact n11636_0_0j1
  · exact n11636_0_0j2
  · exact n11636_0_0j3
  · exact n11636_0_0j4
  · exact n11636_0_0j5
  · exact n11636_0_0j6
  · exact n11636_0_0j7
  · exact n11636_0_0j8
  · exact n11636_0_0j9
  · exact n11636_0_0j10
private theorem n11637_0_0j0 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t0
private theorem n11637_0_0j1 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t1
private theorem n11637_0_0j2 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t2
private theorem n11637_0_0j3 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t3
private theorem n11637_0_0j5 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t5
private theorem n11637_0_0j6 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11637_0_0v (fun _ => activeSpan139) n11637_0_0t6
private theorem n11637_0_0j7 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t7
private theorem n11637_0_0j8 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t8
private theorem n11637_0_0j9 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11637_0_0v (by simp) n11637_0_0t9
private theorem n11637_0_0j4 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11637_valid endpointValue11638_valid endpointPass11637_4
private theorem n11637_0_0j10 : SpanFeatureComponent (atomOwner ⟨11637,by decide⟩) 139 (⟨61915427,88473600,by decide,by decide⟩ : ℚ) (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11637_valid endpointValue11638_valid endpointPass11637_10
theorem atomReplay11637 : Numerics.SpanFeatureBounds (atomOwner ⟨11637,by decide⟩) (atomSpan ⟨11637,by decide⟩) (atomLeft ⟨11637,by decide⟩) (atomRight ⟨11637,by decide⟩) := by
  have hs : atomSpan ⟨11637,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11637,by decide⟩ = (⟨61915427,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11637,by decide⟩ = (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11637_0_0j0
  · exact n11637_0_0j1
  · exact n11637_0_0j2
  · exact n11637_0_0j3
  · exact n11637_0_0j4
  · exact n11637_0_0j5
  · exact n11637_0_0j6
  · exact n11637_0_0j7
  · exact n11637_0_0j8
  · exact n11637_0_0j9
  · exact n11637_0_0j10
private theorem n11638_0_0j0 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t0
private theorem n11638_0_0j1 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t1
private theorem n11638_0_0j2 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t2
private theorem n11638_0_0j3 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t3
private theorem n11638_0_0j5 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t5
private theorem n11638_0_0j6 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11638_0_0v (fun _ => activeSpan139) n11638_0_0t6
private theorem n11638_0_0j7 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t7
private theorem n11638_0_0j8 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t8
private theorem n11638_0_0j9 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11638_0_0v (by simp) n11638_0_0t9
private theorem n11638_0_0j4 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11638_valid endpointValue11639_valid endpointPass11638_4
private theorem n11638_0_0j10 : SpanFeatureComponent (atomOwner ⟨11638,by decide⟩) 139 (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) (⟨18345719,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11638_valid endpointValue11639_valid endpointPass11638_10
theorem atomReplay11638 : Numerics.SpanFeatureBounds (atomOwner ⟨11638,by decide⟩) (atomSpan ⟨11638,by decide⟩) (atomLeft ⟨11638,by decide⟩) (atomRight ⟨11638,by decide⟩) := by
  have hs : atomSpan ⟨11638,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11638,by decide⟩ = (⟨3962631763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11638,by decide⟩ = (⟨18345719,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11638_0_0j0
  · exact n11638_0_0j1
  · exact n11638_0_0j2
  · exact n11638_0_0j3
  · exact n11638_0_0j4
  · exact n11638_0_0j5
  · exact n11638_0_0j6
  · exact n11638_0_0j7
  · exact n11638_0_0j8
  · exact n11638_0_0j9
  · exact n11638_0_0j10
private theorem n11639_0_0j0 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t0
private theorem n11639_0_0j1 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t1
private theorem n11639_0_0j2 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t2
private theorem n11639_0_0j3 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t3
private theorem n11639_0_0j5 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t5
private theorem n11639_0_0j6 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11639_0_0v (fun _ => activeSpan139) n11639_0_0t6
private theorem n11639_0_0j7 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t7
private theorem n11639_0_0j8 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t8
private theorem n11639_0_0j9 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11639_0_0v (by simp) n11639_0_0t9
private theorem n11639_0_0j4 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11639_valid endpointValue11640_valid endpointPass11639_4
private theorem n11639_0_0j10 : SpanFeatureComponent (atomOwner ⟨11639,by decide⟩) 139 (⟨18345719,26214400,by decide,by decide⟩ : ℚ) (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11639_valid endpointValue11640_valid endpointPass11639_10
theorem atomReplay11639 : Numerics.SpanFeatureBounds (atomOwner ⟨11639,by decide⟩) (atomSpan ⟨11639,by decide⟩) (atomLeft ⟨11639,by decide⟩) (atomRight ⟨11639,by decide⟩) := by
  have hs : atomSpan ⟨11639,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11639,by decide⟩ = (⟨18345719,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11639,by decide⟩ = (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11639_0_0j0
  · exact n11639_0_0j1
  · exact n11639_0_0j2
  · exact n11639_0_0j3
  · exact n11639_0_0j4
  · exact n11639_0_0j5
  · exact n11639_0_0j6
  · exact n11639_0_0j7
  · exact n11639_0_0j8
  · exact n11639_0_0j9
  · exact n11639_0_0j10
private theorem n11640_0_0j0 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t0
private theorem n11640_0_0j1 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t1
private theorem n11640_0_0j2 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t2
private theorem n11640_0_0j3 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t3
private theorem n11640_0_0j5 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t5
private theorem n11640_0_0j6 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11640_0_0v (fun _ => activeSpan139) n11640_0_0t6
private theorem n11640_0_0j7 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t7
private theorem n11640_0_0j8 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t8
private theorem n11640_0_0j9 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11640_0_0v (by simp) n11640_0_0t9
private theorem n11640_0_0j4 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11640_valid endpointValue11641_valid endpointPass11640_4
private theorem n11640_0_0j10 : SpanFeatureComponent (atomOwner ⟨11640,by decide⟩) 139 (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) (⟨1547953,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11640_valid endpointValue11641_valid endpointPass11640_10
theorem atomReplay11640 : Numerics.SpanFeatureBounds (atomOwner ⟨11640,by decide⟩) (atomSpan ⟨11640,by decide⟩) (atomLeft ⟨11640,by decide⟩) (atomRight ⟨11640,by decide⟩) := by
  have hs : atomSpan ⟨11640,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11640,by decide⟩ = (⟨792543589,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11640,by decide⟩ = (⟨1547953,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11640_0_0j0
  · exact n11640_0_0j1
  · exact n11640_0_0j2
  · exact n11640_0_0j3
  · exact n11640_0_0j4
  · exact n11640_0_0j5
  · exact n11640_0_0j6
  · exact n11640_0_0j7
  · exact n11640_0_0j8
  · exact n11640_0_0j9
  · exact n11640_0_0j10
private theorem n11641_0_0j0 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t0
private theorem n11641_0_0j1 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t1
private theorem n11641_0_0j2 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t2
private theorem n11641_0_0j3 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t3
private theorem n11641_0_0j5 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t5
private theorem n11641_0_0j6 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11641_0_0v (fun _ => activeSpan139) n11641_0_0t6
private theorem n11641_0_0j7 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t7
private theorem n11641_0_0j8 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t8
private theorem n11641_0_0j9 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11641_0_0v (by simp) n11641_0_0t9
private theorem n11641_0_0j4 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11641_valid endpointValue11642_valid endpointPass11641_4
private theorem n11641_0_0j10 : SpanFeatureComponent (atomOwner ⟨11641,by decide⟩) 139 (⟨1547953,2211840,by decide,by decide⟩ : ℚ) (⟨146770389,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11641_valid endpointValue11642_valid endpointPass11641_10
theorem atomReplay11641 : Numerics.SpanFeatureBounds (atomOwner ⟨11641,by decide⟩) (atomSpan ⟨11641,by decide⟩) (atomLeft ⟨11641,by decide⟩) (atomRight ⟨11641,by decide⟩) := by
  have hs : atomSpan ⟨11641,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11641,by decide⟩ = (⟨1547953,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11641,by decide⟩ = (⟨146770389,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11641_0_0j0
  · exact n11641_0_0j1
  · exact n11641_0_0j2
  · exact n11641_0_0j3
  · exact n11641_0_0j4
  · exact n11641_0_0j5
  · exact n11641_0_0j6
  · exact n11641_0_0j7
  · exact n11641_0_0j8
  · exact n11641_0_0j9
  · exact n11641_0_0j10
private theorem n11642_0_0j0 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t0
private theorem n11642_0_0j1 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t1
private theorem n11642_0_0j2 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t2
private theorem n11642_0_0j3 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t3
private theorem n11642_0_0j5 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t5
private theorem n11642_0_0j6 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11642_0_0v (fun _ => activeSpan139) n11642_0_0t6
private theorem n11642_0_0j7 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t7
private theorem n11642_0_0j8 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t8
private theorem n11642_0_0j9 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11642_0_0v (by simp) n11642_0_0t9
private theorem n11642_0_0j4 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11642_valid endpointValue11643_valid endpointPass11642_4
private theorem n11642_0_0j10 : SpanFeatureComponent (atomOwner ⟨11642,by decide⟩) 139 (⟨146770389,209715200,by decide,by decide⟩ : ℚ) (⟨495355051,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11642_valid endpointValue11643_valid endpointPass11642_10
theorem atomReplay11642 : Numerics.SpanFeatureBounds (atomOwner ⟨11642,by decide⟩) (atomSpan ⟨11642,by decide⟩) (atomLeft ⟨11642,by decide⟩) (atomRight ⟨11642,by decide⟩) := by
  have hs : atomSpan ⟨11642,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11642,by decide⟩ = (⟨146770389,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11642,by decide⟩ = (⟨495355051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11642_0_0j0
  · exact n11642_0_0j1
  · exact n11642_0_0j2
  · exact n11642_0_0j3
  · exact n11642_0_0j4
  · exact n11642_0_0j5
  · exact n11642_0_0j6
  · exact n11642_0_0j7
  · exact n11642_0_0j8
  · exact n11642_0_0j9
  · exact n11642_0_0j10
private theorem n11643_0_0j0 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t0
private theorem n11643_0_0j1 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t1
private theorem n11643_0_0j2 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t2
private theorem n11643_0_0j3 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t3
private theorem n11643_0_0j5 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t5
private theorem n11643_0_0j6 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11643_0_0v (fun _ => activeSpan139) n11643_0_0t6
private theorem n11643_0_0j7 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t7
private theorem n11643_0_0j8 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t8
private theorem n11643_0_0j9 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11643_0_0v (by simp) n11643_0_0t9
private theorem n11643_0_0j4 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11643_valid endpointValue11644_valid endpointPass11643_4
private theorem n11643_0_0j10 : SpanFeatureComponent (atomOwner ⟨11643,by decide⟩) 139 (⟨495355051,707788800,by decide,by decide⟩ : ℚ) (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11643_valid endpointValue11644_valid endpointPass11643_10
theorem atomReplay11643 : Numerics.SpanFeatureBounds (atomOwner ⟨11643,by decide⟩) (atomSpan ⟨11643,by decide⟩) (atomLeft ⟨11643,by decide⟩) (atomRight ⟨11643,by decide⟩) := by
  have hs : atomSpan ⟨11643,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11643,by decide⟩ = (⟨495355051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11643,by decide⟩ = (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11643_0_0j0
  · exact n11643_0_0j1
  · exact n11643_0_0j2
  · exact n11643_0_0j3
  · exact n11643_0_0j4
  · exact n11643_0_0j5
  · exact n11643_0_0j6
  · exact n11643_0_0j7
  · exact n11643_0_0j8
  · exact n11643_0_0j9
  · exact n11643_0_0j10
private theorem n11644_0_0j0 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t0
private theorem n11644_0_0j1 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t1
private theorem n11644_0_0j2 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t2
private theorem n11644_0_0j3 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t3
private theorem n11644_0_0j5 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t5
private theorem n11644_0_0j6 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11644_0_0v (fun _ => activeSpan139) n11644_0_0t6
private theorem n11644_0_0j7 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t7
private theorem n11644_0_0j8 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t8
private theorem n11644_0_0j9 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11644_0_0v (by simp) n11644_0_0t9
private theorem n11644_0_0j4 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11644_valid endpointValue11645_valid endpointPass11644_4
private theorem n11644_0_0j10 : SpanFeatureComponent (atomOwner ⟨11644,by decide⟩) 139 (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) (⟨458671,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11644_valid endpointValue11645_valid endpointPass11644_10
theorem atomReplay11644 : Numerics.SpanFeatureBounds (atomOwner ⟨11644,by decide⟩) (atomSpan ⟨11644,by decide⟩) (atomLeft ⟨11644,by decide⟩) (atomRight ⟨11644,by decide⟩) := by
  have hs : atomSpan ⟨11644,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11644,by decide⟩ = (⟨3962879389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11644,by decide⟩ = (⟨458671,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11644_0_0j0
  · exact n11644_0_0j1
  · exact n11644_0_0j2
  · exact n11644_0_0j3
  · exact n11644_0_0j4
  · exact n11644_0_0j5
  · exact n11644_0_0j6
  · exact n11644_0_0j7
  · exact n11644_0_0j8
  · exact n11644_0_0j9
  · exact n11644_0_0j10
private theorem n11645_0_0j0 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t0
private theorem n11645_0_0j1 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t1
private theorem n11645_0_0j2 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t2
private theorem n11645_0_0j3 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t3
private theorem n11645_0_0j5 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t5
private theorem n11645_0_0j6 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11645_0_0v (fun _ => activeSpan139) n11645_0_0t6
private theorem n11645_0_0j7 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t7
private theorem n11645_0_0j8 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t8
private theorem n11645_0_0j9 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11645_0_0v (by simp) n11645_0_0t9
private theorem n11645_0_0j4 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11645_valid endpointValue11646_valid endpointPass11645_4
private theorem n11645_0_0j10 : SpanFeatureComponent (atomOwner ⟨11645,by decide⟩) 139 (⟨458671,655360,by decide,by decide⟩ : ℚ) (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11645_valid endpointValue11646_valid endpointPass11645_10
theorem atomReplay11645 : Numerics.SpanFeatureBounds (atomOwner ⟨11645,by decide⟩) (atomSpan ⟨11645,by decide⟩) (atomLeft ⟨11645,by decide⟩) (atomRight ⟨11645,by decide⟩) := by
  have hs : atomSpan ⟨11645,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11645,by decide⟩ = (⟨458671,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11645,by decide⟩ = (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11645_0_0j0
  · exact n11645_0_0j1
  · exact n11645_0_0j2
  · exact n11645_0_0j3
  · exact n11645_0_0j4
  · exact n11645_0_0j5
  · exact n11645_0_0j6
  · exact n11645_0_0j7
  · exact n11645_0_0j8
  · exact n11645_0_0j9
  · exact n11645_0_0j10
private theorem n11646_0_0j0 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t0
private theorem n11646_0_0j1 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t1
private theorem n11646_0_0j2 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t2
private theorem n11646_0_0j3 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t3
private theorem n11646_0_0j5 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t5
private theorem n11646_0_0j6 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11646_0_0v (fun _ => activeSpan139) n11646_0_0t6
private theorem n11646_0_0j7 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t7
private theorem n11646_0_0j8 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t8
private theorem n11646_0_0j9 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11646_0_0v (by simp) n11646_0_0t9
private theorem n11646_0_0j4 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11646_valid endpointValue11647_valid endpointPass11646_4
private theorem n11646_0_0j10 : SpanFeatureComponent (atomOwner ⟨11646,by decide⟩) 139 (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) (⟨495373841,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11646_valid endpointValue11647_valid endpointPass11646_10
theorem atomReplay11646 : Numerics.SpanFeatureBounds (atomOwner ⟨11646,by decide⟩) (atomSpan ⟨11646,by decide⟩) (atomLeft ⟨11646,by decide⟩) (atomRight ⟨11646,by decide⟩) := by
  have hs : atomSpan ⟨11646,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11646,by decide⟩ = (⟨792590911,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11646,by decide⟩ = (⟨495373841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11646_0_0j0
  · exact n11646_0_0j1
  · exact n11646_0_0j2
  · exact n11646_0_0j3
  · exact n11646_0_0j4
  · exact n11646_0_0j5
  · exact n11646_0_0j6
  · exact n11646_0_0j7
  · exact n11646_0_0j8
  · exact n11646_0_0j9
  · exact n11646_0_0j10
private theorem n11647_0_0j0 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t0
private theorem n11647_0_0j1 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t1
private theorem n11647_0_0j2 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t2
private theorem n11647_0_0j3 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t3
private theorem n11647_0_0j5 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t5
private theorem n11647_0_0j6 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11647_0_0v (fun _ => activeSpan139) n11647_0_0t6
private theorem n11647_0_0j7 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t7
private theorem n11647_0_0j8 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t8
private theorem n11647_0_0j9 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11647_0_0v (by simp) n11647_0_0t9
private theorem n11647_0_0j4 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11647_valid endpointValue11648_valid endpointPass11647_4
private theorem n11647_0_0j10 : SpanFeatureComponent (atomOwner ⟨11647,by decide⟩) 139 (⟨495373841,707788800,by decide,by decide⟩ : ℚ) (⟨146778739,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11647_valid endpointValue11648_valid endpointPass11647_10
theorem atomReplay11647 : Numerics.SpanFeatureBounds (atomOwner ⟨11647,by decide⟩) (atomSpan ⟨11647,by decide⟩) (atomLeft ⟨11647,by decide⟩) (atomRight ⟨11647,by decide⟩) := by
  have hs : atomSpan ⟨11647,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11647,by decide⟩ = (⟨495373841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11647,by decide⟩ = (⟨146778739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11647_0_0j0
  · exact n11647_0_0j1
  · exact n11647_0_0j2
  · exact n11647_0_0j3
  · exact n11647_0_0j4
  · exact n11647_0_0j5
  · exact n11647_0_0j6
  · exact n11647_0_0j7
  · exact n11647_0_0j8
  · exact n11647_0_0j9
  · exact n11647_0_0j10

theorem replayPart363 : CoversIndices AtomReplayed 11616 11648 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11616 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11616
  · intro h
    exact atomReplay11617
  · intro h
    exact atomReplay11618
  · intro h
    exact atomReplay11619
  · intro h
    exact atomReplay11620
  · intro h
    exact atomReplay11621
  · intro h
    exact atomReplay11622
  · intro h
    exact atomReplay11623
  · intro h
    exact atomReplay11624
  · intro h
    exact atomReplay11625
  · intro h
    exact atomReplay11626
  · intro h
    exact atomReplay11627
  · intro h
    exact atomReplay11628
  · intro h
    exact atomReplay11629
  · intro h
    exact atomReplay11630
  · intro h
    exact atomReplay11631
  · intro h
    exact atomReplay11632
  · intro h
    exact atomReplay11633
  · intro h
    exact atomReplay11634
  · intro h
    exact atomReplay11635
  · intro h
    exact atomReplay11636
  · intro h
    exact atomReplay11637
  · intro h
    exact atomReplay11638
  · intro h
    exact atomReplay11639
  · intro h
    exact atomReplay11640
  · intro h
    exact atomReplay11641
  · intro h
    exact atomReplay11642
  · intro h
    exact atomReplay11643
  · intro h
    exact atomReplay11644
  · intro h
    exact atomReplay11645
  · intro h
    exact atomReplay11646
  · intro h
    exact atomReplay11647
end Frankl.CertificateFeature
