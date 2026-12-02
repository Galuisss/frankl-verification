import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part362
import Frankl.CertificateFeatureReplay.Part360
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11584_0_0j0 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t0
private theorem n11584_0_0j1 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t1
private theorem n11584_0_0j2 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t2
private theorem n11584_0_0j3 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t3
private theorem n11584_0_0j5 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t5
private theorem n11584_0_0j6 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11584_0_0v (fun _ => activeSpan139) n11584_0_0t6
private theorem n11584_0_0j7 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t7
private theorem n11584_0_0j8 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t8
private theorem n11584_0_0j9 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11584_0_0v (by simp) n11584_0_0t9
private theorem n11584_0_0j4 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11584_valid endpointValue11585_valid endpointPass11584_4
private theorem n11584_0_0j10 : SpanFeatureComponent (atomOwner ⟨11584,by decide⟩) 139 (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) (⟨3666371,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11584_valid endpointValue11585_valid endpointPass11584_10
theorem atomReplay11584 : Numerics.SpanFeatureBounds (atomOwner ⟨11584,by decide⟩) (atomSpan ⟨11584,by decide⟩) (atomLeft ⟨11584,by decide⟩) (atomRight ⟨11584,by decide⟩) := by
  have hs : atomSpan ⟨11584,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11584,by decide⟩ = (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11584,by decide⟩ = (⟨3666371,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11584_0_0j0
  · exact n11584_0_0j1
  · exact n11584_0_0j2
  · exact n11584_0_0j3
  · exact n11584_0_0j4
  · exact n11584_0_0j5
  · exact n11584_0_0j6
  · exact n11584_0_0j7
  · exact n11584_0_0j8
  · exact n11584_0_0j9
  · exact n11584_0_0j10
private theorem n11585_0_0j0 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t0
private theorem n11585_0_0j1 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t1
private theorem n11585_0_0j2 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t2
private theorem n11585_0_0j3 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t3
private theorem n11585_0_0j5 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t5
private theorem n11585_0_0j6 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11585_0_0v (fun _ => activeSpan139) n11585_0_0t6
private theorem n11585_0_0j7 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t7
private theorem n11585_0_0j8 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t8
private theorem n11585_0_0j9 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11585_0_0v (by simp) n11585_0_0t9
private theorem n11585_0_0j4 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11585_valid endpointValue11586_valid endpointPass11585_4
private theorem n11585_0_0j10 : SpanFeatureComponent (atomOwner ⟨11585,by decide⟩) 139 (⟨3666371,5242880,by decide,by decide⟩ : ℚ) (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11585_valid endpointValue11586_valid endpointPass11585_10
theorem atomReplay11585 : Numerics.SpanFeatureBounds (atomOwner ⟨11585,by decide⟩) (atomSpan ⟨11585,by decide⟩) (atomLeft ⟨11585,by decide⟩) (atomRight ⟨11585,by decide⟩) := by
  have hs : atomSpan ⟨11585,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11585,by decide⟩ = (⟨3666371,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11585,by decide⟩ = (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11585_0_0j0
  · exact n11585_0_0j1
  · exact n11585_0_0j2
  · exact n11585_0_0j3
  · exact n11585_0_0j4
  · exact n11585_0_0j5
  · exact n11585_0_0j6
  · exact n11585_0_0j7
  · exact n11585_0_0j8
  · exact n11585_0_0j9
  · exact n11585_0_0j10
private theorem n11586_0_0j0 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t0
private theorem n11586_0_0j1 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t1
private theorem n11586_0_0j2 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t2
private theorem n11586_0_0j3 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t3
private theorem n11586_0_0j5 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t5
private theorem n11586_0_0j6 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11586_0_0v (fun _ => activeSpan139) n11586_0_0t6
private theorem n11586_0_0j7 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t7
private theorem n11586_0_0j8 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t8
private theorem n11586_0_0j9 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11586_0_0v (by simp) n11586_0_0t9
private theorem n11586_0_0j4 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11586_valid endpointValue11587_valid endpointPass11586_4
private theorem n11586_0_0j10 : SpanFeatureComponent (atomOwner ⟨11586,by decide⟩) 139 (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11586_valid endpointValue11587_valid endpointPass11586_10
theorem atomReplay11586 : Numerics.SpanFeatureBounds (atomOwner ⟨11586,by decide⟩) (atomSpan ⟨11586,by decide⟩) (atomLeft ⟨11586,by decide⟩) (atomRight ⟨11586,by decide⟩) := by
  have hs : atomSpan ⟨11586,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11586,by decide⟩ = (⟨31677762347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11586,by decide⟩ = (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11586_0_0j0
  · exact n11586_0_0j1
  · exact n11586_0_0j2
  · exact n11586_0_0j3
  · exact n11586_0_0j4
  · exact n11586_0_0j5
  · exact n11586_0_0j6
  · exact n11586_0_0j7
  · exact n11586_0_0j8
  · exact n11586_0_0j9
  · exact n11586_0_0j10
private theorem n11587_0_0j0 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t0
private theorem n11587_0_0j1 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t1
private theorem n11587_0_0j2 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t2
private theorem n11587_0_0j3 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t3
private theorem n11587_0_0j5 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t5
private theorem n11587_0_0j6 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11587_0_0v (fun _ => activeSpan139) n11587_0_0t6
private theorem n11587_0_0j7 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t7
private theorem n11587_0_0j8 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t8
private theorem n11587_0_0j9 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11587_0_0v (by simp) n11587_0_0t9
private theorem n11587_0_0j4 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11587_valid endpointValue11588_valid endpointPass11587_4
private theorem n11587_0_0j10 : SpanFeatureComponent (atomOwner ⟨11587,by decide⟩) 139 (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) (⟨7734059,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11587_valid endpointValue11588_valid endpointPass11587_10
theorem atomReplay11587 : Numerics.SpanFeatureBounds (atomOwner ⟨11587,by decide⟩) (atomSpan ⟨11587,by decide⟩) (atomLeft ⟨11587,by decide⟩) (atomRight ⟨11587,by decide⟩) := by
  have hs : atomSpan ⟨11587,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11587,by decide⟩ = (⟨3959759753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11587,by decide⟩ = (⟨7734059,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11587_0_0j0
  · exact n11587_0_0j1
  · exact n11587_0_0j2
  · exact n11587_0_0j3
  · exact n11587_0_0j4
  · exact n11587_0_0j5
  · exact n11587_0_0j6
  · exact n11587_0_0j7
  · exact n11587_0_0j8
  · exact n11587_0_0j9
  · exact n11587_0_0j10
private theorem n11588_0_0j0 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t0
private theorem n11588_0_0j1 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t1
private theorem n11588_0_0j2 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t2
private theorem n11588_0_0j3 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t3
private theorem n11588_0_0j5 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t5
private theorem n11588_0_0j6 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11588_0_0v (fun _ => activeSpan139) n11588_0_0t6
private theorem n11588_0_0j7 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t7
private theorem n11588_0_0j8 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t8
private theorem n11588_0_0j9 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11588_0_0v (by simp) n11588_0_0t9
private theorem n11588_0_0j4 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11588_valid endpointValue11589_valid endpointPass11588_4
private theorem n11588_0_0j10 : SpanFeatureComponent (atomOwner ⟨11588,by decide⟩) 139 (⟨7734059,11059200,by decide,by decide⟩ : ℚ) (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11588_valid endpointValue11589_valid endpointPass11588_10
theorem atomReplay11588 : Numerics.SpanFeatureBounds (atomOwner ⟨11588,by decide⟩) (atomSpan ⟨11588,by decide⟩) (atomLeft ⟨11588,by decide⟩) (atomRight ⟨11588,by decide⟩) := by
  have hs : atomSpan ⟨11588,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11588,by decide⟩ = (⟨7734059,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11588,by decide⟩ = (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11588_0_0j0
  · exact n11588_0_0j1
  · exact n11588_0_0j2
  · exact n11588_0_0j3
  · exact n11588_0_0j4
  · exact n11588_0_0j5
  · exact n11588_0_0j6
  · exact n11588_0_0j7
  · exact n11588_0_0j8
  · exact n11588_0_0j9
  · exact n11588_0_0j10
private theorem n11589_0_0j0 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t0
private theorem n11589_0_0j1 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t1
private theorem n11589_0_0j2 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t2
private theorem n11589_0_0j3 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t3
private theorem n11589_0_0j5 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t5
private theorem n11589_0_0j6 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11589_0_0v (fun _ => activeSpan139) n11589_0_0t6
private theorem n11589_0_0j7 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t7
private theorem n11589_0_0j8 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t8
private theorem n11589_0_0j9 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11589_0_0v (by simp) n11589_0_0t9
private theorem n11589_0_0j4 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11589_valid endpointValue11590_valid endpointPass11589_4
private theorem n11589_0_0j10 : SpanFeatureComponent (atomOwner ⟨11589,by decide⟩) 139 (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) (⟨146663557,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11589_valid endpointValue11590_valid endpointPass11589_10
theorem atomReplay11589 : Numerics.SpanFeatureBounds (atomOwner ⟨11589,by decide⟩) (atomSpan ⟨11589,by decide⟩) (atomLeft ⟨11589,by decide⟩) (atomRight ⟨11589,by decide⟩) := by
  have hs : atomSpan ⟨11589,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11589,by decide⟩ = (⟨6335803523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11589,by decide⟩ = (⟨146663557,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11589_0_0j0
  · exact n11589_0_0j1
  · exact n11589_0_0j2
  · exact n11589_0_0j3
  · exact n11589_0_0j4
  · exact n11589_0_0j5
  · exact n11589_0_0j6
  · exact n11589_0_0j7
  · exact n11589_0_0j8
  · exact n11589_0_0j9
  · exact n11589_0_0j10
private theorem n11590_0_0j0 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t0
private theorem n11590_0_0j1 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t1
private theorem n11590_0_0j2 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t2
private theorem n11590_0_0j3 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t3
private theorem n11590_0_0j5 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t5
private theorem n11590_0_0j6 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11590_0_0v (fun _ => activeSpan139) n11590_0_0t6
private theorem n11590_0_0j7 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t7
private theorem n11590_0_0j8 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t8
private theorem n11590_0_0j9 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11590_0_0v (by simp) n11590_0_0t9
private theorem n11590_0_0j4 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11590_valid endpointValue11591_valid endpointPass11590_4
private theorem n11590_0_0j10 : SpanFeatureComponent (atomOwner ⟨11590,by decide⟩) 139 (⟨146663557,209715200,by decide,by decide⟩ : ℚ) (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11590_valid endpointValue11591_valid endpointPass11590_10
theorem atomReplay11590 : Numerics.SpanFeatureBounds (atomOwner ⟨11590,by decide⟩) (atomSpan ⟨11590,by decide⟩) (atomLeft ⟨11590,by decide⟩) (atomRight ⟨11590,by decide⟩) := by
  have hs : atomSpan ⟨11590,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11590,by decide⟩ = (⟨146663557,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11590,by decide⟩ = (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11590_0_0j0
  · exact n11590_0_0j1
  · exact n11590_0_0j2
  · exact n11590_0_0j3
  · exact n11590_0_0j4
  · exact n11590_0_0j5
  · exact n11590_0_0j6
  · exact n11590_0_0j7
  · exact n11590_0_0j8
  · exact n11590_0_0j9
  · exact n11590_0_0j10
private theorem n11591_0_0j0 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t0
private theorem n11591_0_0j1 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t1
private theorem n11591_0_0j2 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t2
private theorem n11591_0_0j3 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t3
private theorem n11591_0_0j5 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t5
private theorem n11591_0_0j6 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11591_0_0v (fun _ => activeSpan139) n11591_0_0t6
private theorem n11591_0_0j7 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t7
private theorem n11591_0_0j8 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t8
private theorem n11591_0_0j9 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11591_0_0v (by simp) n11591_0_0t9
private theorem n11591_0_0j4 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11591_valid endpointValue11592_valid endpointPass11591_4
private theorem n11591_0_0j10 : SpanFeatureComponent (atomOwner ⟨11591,by decide⟩) 139 (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) (⟨98999831,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11591_valid endpointValue11592_valid endpointPass11591_10
theorem atomReplay11591 : Numerics.SpanFeatureBounds (atomOwner ⟨11591,by decide⟩) (atomSpan ⟨11591,by decide⟩) (atomLeft ⟨11591,by decide⟩) (atomRight ⟨11591,by decide⟩) := by
  have hs : atomSpan ⟨11591,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11591,by decide⟩ = (⟨31679637749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11591,by decide⟩ = (⟨98999831,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11591_0_0j0
  · exact n11591_0_0j1
  · exact n11591_0_0j2
  · exact n11591_0_0j3
  · exact n11591_0_0j4
  · exact n11591_0_0j5
  · exact n11591_0_0j6
  · exact n11591_0_0j7
  · exact n11591_0_0j8
  · exact n11591_0_0j9
  · exact n11591_0_0j10
private theorem n11592_0_0j0 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t0
private theorem n11592_0_0j1 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t1
private theorem n11592_0_0j2 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t2
private theorem n11592_0_0j3 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t3
private theorem n11592_0_0j5 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t5
private theorem n11592_0_0j6 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11592_0_0v (fun _ => activeSpan139) n11592_0_0t6
private theorem n11592_0_0j7 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t7
private theorem n11592_0_0j8 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t8
private theorem n11592_0_0j9 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11592_0_0v (by simp) n11592_0_0t9
private theorem n11592_0_0j4 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11592_valid endpointValue11593_valid endpointPass11592_4
private theorem n11592_0_0j10 : SpanFeatureComponent (atomOwner ⟨11592,by decide⟩) 139 (⟨98999831,141557760,by decide,by decide⟩ : ℚ) (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11592_valid endpointValue11593_valid endpointPass11592_10
theorem atomReplay11592 : Numerics.SpanFeatureBounds (atomOwner ⟨11592,by decide⟩) (atomSpan ⟨11592,by decide⟩) (atomLeft ⟨11592,by decide⟩) (atomRight ⟨11592,by decide⟩) := by
  have hs : atomSpan ⟨11592,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11592,by decide⟩ = (⟨98999831,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11592,by decide⟩ = (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11592_0_0j0
  · exact n11592_0_0j1
  · exact n11592_0_0j2
  · exact n11592_0_0j3
  · exact n11592_0_0j4
  · exact n11592_0_0j5
  · exact n11592_0_0j6
  · exact n11592_0_0j7
  · exact n11592_0_0j8
  · exact n11592_0_0j9
  · exact n11592_0_0j10
private theorem n11593_0_0j0 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t0
private theorem n11593_0_0j1 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t1
private theorem n11593_0_0j2 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t2
private theorem n11593_0_0j3 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t3
private theorem n11593_0_0j5 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t5
private theorem n11593_0_0j6 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11593_0_0v (fun _ => activeSpan139) n11593_0_0t6
private theorem n11593_0_0j7 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t7
private theorem n11593_0_0j8 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t8
private theorem n11593_0_0j9 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11593_0_0v (by simp) n11593_0_0t9
private theorem n11593_0_0j4 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11593_valid endpointValue11594_valid endpointPass11593_4
private theorem n11593_0_0j10 : SpanFeatureComponent (atomOwner ⟨11593,by decide⟩) 139 (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) (⟨2291751,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11593_valid endpointValue11594_valid endpointPass11593_10
theorem atomReplay11593 : Numerics.SpanFeatureBounds (atomOwner ⟨11593,by decide⟩) (atomSpan ⟨11593,by decide⟩) (atomLeft ⟨11593,by decide⟩) (atomRight ⟨11593,by decide⟩) := by
  have hs : atomSpan ⟨11593,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11593,by decide⟩ = (⟨792013961,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11593,by decide⟩ = (⟨2291751,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11593_0_0j0
  · exact n11593_0_0j1
  · exact n11593_0_0j2
  · exact n11593_0_0j3
  · exact n11593_0_0j4
  · exact n11593_0_0j5
  · exact n11593_0_0j6
  · exact n11593_0_0j7
  · exact n11593_0_0j8
  · exact n11593_0_0j9
  · exact n11593_0_0j10
private theorem n11594_0_0j0 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t0
private theorem n11594_0_0j1 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t1
private theorem n11594_0_0j2 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t2
private theorem n11594_0_0j3 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t3
private theorem n11594_0_0j5 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t5
private theorem n11594_0_0j6 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11594_0_0v (fun _ => activeSpan139) n11594_0_0t6
private theorem n11594_0_0j7 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t7
private theorem n11594_0_0j8 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t8
private theorem n11594_0_0j9 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11594_0_0v (by simp) n11594_0_0t9
private theorem n11594_0_0j4 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11594_valid endpointValue11595_valid endpointPass11594_4
private theorem n11594_0_0j10 : SpanFeatureComponent (atomOwner ⟨11594,by decide⟩) 139 (⟨2291751,3276800,by decide,by decide⟩ : ℚ) (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11594_valid endpointValue11595_valid endpointPass11594_10
theorem atomReplay11594 : Numerics.SpanFeatureBounds (atomOwner ⟨11594,by decide⟩) (atomSpan ⟨11594,by decide⟩) (atomLeft ⟨11594,by decide⟩) (atomRight ⟨11594,by decide⟩) := by
  have hs : atomSpan ⟨11594,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11594,by decide⟩ = (⟨2291751,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11594,by decide⟩ = (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11594_0_0j0
  · exact n11594_0_0j1
  · exact n11594_0_0j2
  · exact n11594_0_0j3
  · exact n11594_0_0j4
  · exact n11594_0_0j5
  · exact n11594_0_0j6
  · exact n11594_0_0j7
  · exact n11594_0_0j8
  · exact n11594_0_0j9
  · exact n11594_0_0j10
private theorem n11595_0_0j0 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t0
private theorem n11595_0_0j1 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t1
private theorem n11595_0_0j2 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t2
private theorem n11595_0_0j3 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t3
private theorem n11595_0_0j5 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t5
private theorem n11595_0_0j6 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11595_0_0v (fun _ => activeSpan139) n11595_0_0t6
private theorem n11595_0_0j7 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t7
private theorem n11595_0_0j8 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t8
private theorem n11595_0_0j9 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11595_0_0v (by simp) n11595_0_0t9
private theorem n11595_0_0j4 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11595_valid endpointValue11596_valid endpointPass11595_4
private theorem n11595_0_0j10 : SpanFeatureComponent (atomOwner ⟨11595,by decide⟩) 139 (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11595_valid endpointValue11596_valid endpointPass11595_10
theorem atomReplay11595 : Numerics.SpanFeatureBounds (atomOwner ⟨11595,by decide⟩) (atomSpan ⟨11595,by decide⟩) (atomLeft ⟨11595,by decide⟩) (atomRight ⟨11595,by decide⟩) := by
  have hs : atomSpan ⟨11595,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11595,by decide⟩ = (⟨1267258703,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11595,by decide⟩ = (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11595_0_0j0
  · exact n11595_0_0j1
  · exact n11595_0_0j2
  · exact n11595_0_0j3
  · exact n11595_0_0j4
  · exact n11595_0_0j5
  · exact n11595_0_0j6
  · exact n11595_0_0j7
  · exact n11595_0_0j8
  · exact n11595_0_0j9
  · exact n11595_0_0j10
private theorem n11596_0_0j0 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t0
private theorem n11596_0_0j1 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t1
private theorem n11596_0_0j2 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t2
private theorem n11596_0_0j3 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t3
private theorem n11596_0_0j5 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t5
private theorem n11596_0_0j6 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11596_0_0v (fun _ => activeSpan139) n11596_0_0t6
private theorem n11596_0_0j7 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t7
private theorem n11596_0_0j8 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t8
private theorem n11596_0_0j9 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11596_0_0v (by simp) n11596_0_0t9
private theorem n11596_0_0j4 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11596_valid endpointValue11597_valid endpointPass11596_4
private theorem n11596_0_0j10 : SpanFeatureComponent (atomOwner ⟨11596,by decide⟩) 139 (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) (⟨234681979,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11596_valid endpointValue11597_valid endpointPass11596_10
theorem atomReplay11596 : Numerics.SpanFeatureBounds (atomOwner ⟨11596,by decide⟩) (atomSpan ⟨11596,by decide⟩) (atomLeft ⟨11596,by decide⟩) (atomRight ⟨11596,by decide⟩) := by
  have hs : atomSpan ⟨11596,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11596,by decide⟩ = (⟨3960221003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11596,by decide⟩ = (⟨234681979,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11596_0_0j0
  · exact n11596_0_0j1
  · exact n11596_0_0j2
  · exact n11596_0_0j3
  · exact n11596_0_0j4
  · exact n11596_0_0j5
  · exact n11596_0_0j6
  · exact n11596_0_0j7
  · exact n11596_0_0j8
  · exact n11596_0_0j9
  · exact n11596_0_0j10
private theorem n11597_0_0j0 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t0
private theorem n11597_0_0j1 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t1
private theorem n11597_0_0j2 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t2
private theorem n11597_0_0j3 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t3
private theorem n11597_0_0j5 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t5
private theorem n11597_0_0j6 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11597_0_0v (fun _ => activeSpan139) n11597_0_0t6
private theorem n11597_0_0j7 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t7
private theorem n11597_0_0j8 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t8
private theorem n11597_0_0j9 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11597_0_0v (by simp) n11597_0_0t9
private theorem n11597_0_0j4 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11597_valid endpointValue11598_valid endpointPass11597_4
private theorem n11597_0_0j10 : SpanFeatureComponent (atomOwner ⟨11597,by decide⟩) 139 (⟨234681979,335544320,by decide,by decide⟩ : ℚ) (⟨495036953,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11597_valid endpointValue11598_valid endpointPass11597_10
theorem atomReplay11597 : Numerics.SpanFeatureBounds (atomOwner ⟨11597,by decide⟩) (atomSpan ⟨11597,by decide⟩) (atomLeft ⟨11597,by decide⟩) (atomRight ⟨11597,by decide⟩) := by
  have hs : atomSpan ⟨11597,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11597,by decide⟩ = (⟨234681979,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11597,by decide⟩ = (⟨495036953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11597_0_0j0
  · exact n11597_0_0j1
  · exact n11597_0_0j2
  · exact n11597_0_0j3
  · exact n11597_0_0j4
  · exact n11597_0_0j5
  · exact n11597_0_0j6
  · exact n11597_0_0j7
  · exact n11597_0_0j8
  · exact n11597_0_0j9
  · exact n11597_0_0j10
private theorem n11598_0_0j0 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t0
private theorem n11598_0_0j1 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t1
private theorem n11598_0_0j2 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t2
private theorem n11598_0_0j3 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t3
private theorem n11598_0_0j5 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t5
private theorem n11598_0_0j6 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11598_0_0v (fun _ => activeSpan139) n11598_0_0t6
private theorem n11598_0_0j7 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t7
private theorem n11598_0_0j8 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t8
private theorem n11598_0_0j9 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11598_0_0v (by simp) n11598_0_0t9
private theorem n11598_0_0j4 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11598_valid endpointValue11599_valid endpointPass11598_4
private theorem n11598_0_0j10 : SpanFeatureComponent (atomOwner ⟨11598,by decide⟩) 139 (⟨495036953,707788800,by decide,by decide⟩ : ℚ) (⟨29336071,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11598_valid endpointValue11599_valid endpointPass11598_10
theorem atomReplay11598 : Numerics.SpanFeatureBounds (atomOwner ⟨11598,by decide⟩) (atomSpan ⟨11598,by decide⟩) (atomLeft ⟨11598,by decide⟩) (atomRight ⟨11598,by decide⟩) := by
  have hs : atomSpan ⟨11598,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11598,by decide⟩ = (⟨495036953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11598,by decide⟩ = (⟨29336071,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11598_0_0j0
  · exact n11598_0_0j1
  · exact n11598_0_0j2
  · exact n11598_0_0j3
  · exact n11598_0_0j4
  · exact n11598_0_0j5
  · exact n11598_0_0j6
  · exact n11598_0_0j7
  · exact n11598_0_0j8
  · exact n11598_0_0j9
  · exact n11598_0_0j10
private theorem n11599_0_0j0 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t0
private theorem n11599_0_0j1 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t1
private theorem n11599_0_0j2 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t2
private theorem n11599_0_0j3 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t3
private theorem n11599_0_0j5 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t5
private theorem n11599_0_0j6 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11599_0_0v (fun _ => activeSpan139) n11599_0_0t6
private theorem n11599_0_0j7 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t7
private theorem n11599_0_0j8 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t8
private theorem n11599_0_0j9 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11599_0_0v (by simp) n11599_0_0t9
private theorem n11599_0_0j4 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11599_valid endpointValue11600_valid endpointPass11599_4
private theorem n11599_0_0j10 : SpanFeatureComponent (atomOwner ⟨11599,by decide⟩) 139 (⟨29336071,41943040,by decide,by decide⟩ : ℚ) (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11599_valid endpointValue11600_valid endpointPass11599_10
theorem atomReplay11599 : Numerics.SpanFeatureBounds (atomOwner ⟨11599,by decide⟩) (atomSpan ⟨11599,by decide⟩) (atomLeft ⟨11599,by decide⟩) (atomRight ⟨11599,by decide⟩) := by
  have hs : atomSpan ⟨11599,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11599,by decide⟩ = (⟨29336071,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11599,by decide⟩ = (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11599_0_0j0
  · exact n11599_0_0j1
  · exact n11599_0_0j2
  · exact n11599_0_0j3
  · exact n11599_0_0j4
  · exact n11599_0_0j5
  · exact n11599_0_0j6
  · exact n11599_0_0j7
  · exact n11599_0_0j8
  · exact n11599_0_0j9
  · exact n11599_0_0j10
private theorem n11600_0_0j0 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t0
private theorem n11600_0_0j1 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t1
private theorem n11600_0_0j2 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t2
private theorem n11600_0_0j3 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t3
private theorem n11600_0_0j5 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t5
private theorem n11600_0_0j6 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11600_0_0v (fun _ => activeSpan139) n11600_0_0t6
private theorem n11600_0_0j7 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t7
private theorem n11600_0_0j8 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t8
private theorem n11600_0_0j9 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11600_0_0v (by simp) n11600_0_0t9
private theorem n11600_0_0j4 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11600_valid endpointValue11601_valid endpointPass11600_4
private theorem n11600_0_0j10 : SpanFeatureComponent (atomOwner ⟨11600,by decide⟩) 139 (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) (⟨193381,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11600_valid endpointValue11601_valid endpointPass11600_10
theorem atomReplay11600 : Numerics.SpanFeatureBounds (atomOwner ⟨11600,by decide⟩) (atomSpan ⟨11600,by decide⟩) (atomLeft ⟨11600,by decide⟩) (atomRight ⟨11600,by decide⟩) := by
  have hs : atomSpan ⟨11600,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11600,by decide⟩ = (⟨31683250529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11600,by decide⟩ = (⟨193381,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11600_0_0j0
  · exact n11600_0_0j1
  · exact n11600_0_0j2
  · exact n11600_0_0j3
  · exact n11600_0_0j4
  · exact n11600_0_0j5
  · exact n11600_0_0j6
  · exact n11600_0_0j7
  · exact n11600_0_0j8
  · exact n11600_0_0j9
  · exact n11600_0_0j10
private theorem n11601_0_0j0 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t0
private theorem n11601_0_0j1 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t1
private theorem n11601_0_0j2 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t2
private theorem n11601_0_0j3 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t3
private theorem n11601_0_0j5 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t5
private theorem n11601_0_0j6 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11601_0_0v (fun _ => activeSpan139) n11601_0_0t6
private theorem n11601_0_0j7 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t7
private theorem n11601_0_0j8 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t8
private theorem n11601_0_0j9 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11601_0_0v (by simp) n11601_0_0t9
private theorem n11601_0_0j4 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11601_valid endpointValue11602_valid endpointPass11601_4
private theorem n11601_0_0j10 : SpanFeatureComponent (atomOwner ⟨11601,by decide⟩) 139 (⟨193381,276480,by decide,by decide⟩ : ℚ) (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11601_valid endpointValue11602_valid endpointPass11601_10
theorem atomReplay11601 : Numerics.SpanFeatureBounds (atomOwner ⟨11601,by decide⟩) (atomSpan ⟨11601,by decide⟩) (atomLeft ⟨11601,by decide⟩) (atomRight ⟨11601,by decide⟩) := by
  have hs : atomSpan ⟨11601,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11601,by decide⟩ = (⟨193381,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11601,by decide⟩ = (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11601_0_0j0
  · exact n11601_0_0j1
  · exact n11601_0_0j2
  · exact n11601_0_0j3
  · exact n11601_0_0j4
  · exact n11601_0_0j5
  · exact n11601_0_0j6
  · exact n11601_0_0j7
  · exact n11601_0_0j8
  · exact n11601_0_0j9
  · exact n11601_0_0j10
private theorem n11602_0_0j0 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t0
private theorem n11602_0_0j1 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t1
private theorem n11602_0_0j2 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t2
private theorem n11602_0_0j3 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t3
private theorem n11602_0_0j5 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t5
private theorem n11602_0_0j6 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11602_0_0v (fun _ => activeSpan139) n11602_0_0t6
private theorem n11602_0_0j7 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t7
private theorem n11602_0_0j8 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t8
private theorem n11602_0_0j9 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11602_0_0v (by simp) n11602_0_0t9
private theorem n11602_0_0j4 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11602_valid endpointValue11603_valid endpointPass11602_4
private theorem n11602_0_0j10 : SpanFeatureComponent (atomOwner ⟨11602,by decide⟩) 139 (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) (⟨18336053,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11602_valid endpointValue11603_valid endpointPass11602_10
theorem atomReplay11602 : Numerics.SpanFeatureBounds (atomOwner ⟨11602,by decide⟩) (atomSpan ⟨11602,by decide⟩) (atomLeft ⟨11602,by decide⟩) (atomRight ⟨11602,by decide⟩) := by
  have hs : atomSpan ⟨11602,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11602,by decide⟩ = (⟨3960515503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11602,by decide⟩ = (⟨18336053,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11602_0_0j0
  · exact n11602_0_0j1
  · exact n11602_0_0j2
  · exact n11602_0_0j3
  · exact n11602_0_0j4
  · exact n11602_0_0j5
  · exact n11602_0_0j6
  · exact n11602_0_0j7
  · exact n11602_0_0j8
  · exact n11602_0_0j9
  · exact n11602_0_0j10
private theorem n11603_0_0j0 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t0
private theorem n11603_0_0j1 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t1
private theorem n11603_0_0j2 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t2
private theorem n11603_0_0j3 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t3
private theorem n11603_0_0j5 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t5
private theorem n11603_0_0j6 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11603_0_0v (fun _ => activeSpan139) n11603_0_0t6
private theorem n11603_0_0j7 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t7
private theorem n11603_0_0j8 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t8
private theorem n11603_0_0j9 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11603_0_0v (by simp) n11603_0_0t9
private theorem n11603_0_0j4 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11603_valid endpointValue11604_valid endpointPass11603_4
private theorem n11603_0_0j10 : SpanFeatureComponent (atomOwner ⟨11603,by decide⟩) 139 (⟨18336053,26214400,by decide,by decide⟩ : ℚ) (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11603_valid endpointValue11604_valid endpointPass11603_10
theorem atomReplay11603 : Numerics.SpanFeatureBounds (atomOwner ⟨11603,by decide⟩) (atomSpan ⟨11603,by decide⟩) (atomLeft ⟨11603,by decide⟩) (atomRight ⟨11603,by decide⟩) := by
  have hs : atomSpan ⟨11603,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11603,by decide⟩ = (⟨18336053,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11603,by decide⟩ = (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11603_0_0j0
  · exact n11603_0_0j1
  · exact n11603_0_0j2
  · exact n11603_0_0j3
  · exact n11603_0_0j4
  · exact n11603_0_0j5
  · exact n11603_0_0j6
  · exact n11603_0_0j7
  · exact n11603_0_0j8
  · exact n11603_0_0j9
  · exact n11603_0_0j10
private theorem n11604_0_0j0 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t0
private theorem n11604_0_0j1 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t1
private theorem n11604_0_0j2 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t2
private theorem n11604_0_0j3 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t3
private theorem n11604_0_0j5 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t5
private theorem n11604_0_0j6 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11604_0_0v (fun _ => activeSpan139) n11604_0_0t6
private theorem n11604_0_0j7 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t7
private theorem n11604_0_0j8 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t8
private theorem n11604_0_0j9 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11604_0_0v (by simp) n11604_0_0t9
private theorem n11604_0_0j4 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11604_valid endpointValue11605_valid endpointPass11604_4
private theorem n11604_0_0j10 : SpanFeatureComponent (atomOwner ⟨11604,by decide⟩) 139 (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) (⟨12377279,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11604_valid endpointValue11605_valid endpointPass11604_10
theorem atomReplay11604 : Numerics.SpanFeatureBounds (atomOwner ⟨11604,by decide⟩) (atomSpan ⟨11604,by decide⟩) (atomLeft ⟨11604,by decide⟩) (atomRight ⟨11604,by decide⟩) := by
  have hs : atomSpan ⟨11604,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11604,by decide⟩ = (⟨3960658709,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11604,by decide⟩ = (⟨12377279,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11604_0_0j0
  · exact n11604_0_0j1
  · exact n11604_0_0j2
  · exact n11604_0_0j3
  · exact n11604_0_0j4
  · exact n11604_0_0j5
  · exact n11604_0_0j6
  · exact n11604_0_0j7
  · exact n11604_0_0j8
  · exact n11604_0_0j9
  · exact n11604_0_0j10
private theorem n11605_0_0j0 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t0
private theorem n11605_0_0j1 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t1
private theorem n11605_0_0j2 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t2
private theorem n11605_0_0j3 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t3
private theorem n11605_0_0j5 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t5
private theorem n11605_0_0j6 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11605_0_0v (fun _ => activeSpan139) n11605_0_0t6
private theorem n11605_0_0j7 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t7
private theorem n11605_0_0j8 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t8
private theorem n11605_0_0j9 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11605_0_0v (by simp) n11605_0_0t9
private theorem n11605_0_0j4 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11605_valid endpointValue11606_valid endpointPass11605_4
private theorem n11605_0_0j10 : SpanFeatureComponent (atomOwner ⟨11605,by decide⟩) 139 (⟨12377279,17694720,by decide,by decide⟩ : ℚ) (⟨29339253,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11605_valid endpointValue11606_valid endpointPass11605_10
theorem atomReplay11605 : Numerics.SpanFeatureBounds (atomOwner ⟨11605,by decide⟩) (atomSpan ⟨11605,by decide⟩) (atomLeft ⟨11605,by decide⟩) (atomRight ⟨11605,by decide⟩) := by
  have hs : atomSpan ⟨11605,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11605,by decide⟩ = (⟨12377279,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11605,by decide⟩ = (⟨29339253,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11605_0_0j0
  · exact n11605_0_0j1
  · exact n11605_0_0j2
  · exact n11605_0_0j3
  · exact n11605_0_0j4
  · exact n11605_0_0j5
  · exact n11605_0_0j6
  · exact n11605_0_0j7
  · exact n11605_0_0j8
  · exact n11605_0_0j9
  · exact n11605_0_0j10
private theorem n11606_0_0j0 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t0
private theorem n11606_0_0j1 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t1
private theorem n11606_0_0j2 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t2
private theorem n11606_0_0j3 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t3
private theorem n11606_0_0j5 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t5
private theorem n11606_0_0j6 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11606_0_0v (fun _ => activeSpan139) n11606_0_0t6
private theorem n11606_0_0j7 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t7
private theorem n11606_0_0j8 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t8
private theorem n11606_0_0j9 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11606_0_0v (by simp) n11606_0_0t9
private theorem n11606_0_0j4 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11606_valid endpointValue11607_valid endpointPass11606_4
private theorem n11606_0_0j10 : SpanFeatureComponent (atomOwner ⟨11606,by decide⟩) 139 (⟨29339253,41943040,by decide,by decide⟩ : ℚ) (⟨495108541,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11606_valid endpointValue11607_valid endpointPass11606_10
theorem atomReplay11606 : Numerics.SpanFeatureBounds (atomOwner ⟨11606,by decide⟩) (atomSpan ⟨11606,by decide⟩) (atomLeft ⟨11606,by decide⟩) (atomRight ⟨11606,by decide⟩) := by
  have hs : atomSpan ⟨11606,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11606,by decide⟩ = (⟨29339253,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11606,by decide⟩ = (⟨495108541,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11606_0_0j0
  · exact n11606_0_0j1
  · exact n11606_0_0j2
  · exact n11606_0_0j3
  · exact n11606_0_0j4
  · exact n11606_0_0j5
  · exact n11606_0_0j6
  · exact n11606_0_0j7
  · exact n11606_0_0j8
  · exact n11606_0_0j9
  · exact n11606_0_0j10
private theorem n11607_0_0j0 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t0
private theorem n11607_0_0j1 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t1
private theorem n11607_0_0j2 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t2
private theorem n11607_0_0j3 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t3
private theorem n11607_0_0j5 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t5
private theorem n11607_0_0j6 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11607_0_0v (fun _ => activeSpan139) n11607_0_0t6
private theorem n11607_0_0j7 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t7
private theorem n11607_0_0j8 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t8
private theorem n11607_0_0j9 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11607_0_0v (by simp) n11607_0_0t9
private theorem n11607_0_0j4 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11607_valid endpointValue11608_valid endpointPass11607_4
private theorem n11607_0_0j10 : SpanFeatureComponent (atomOwner ⟨11607,by decide⟩) 139 (⟨495108541,707788800,by decide,by decide⟩ : ℚ) (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11607_valid endpointValue11608_valid endpointPass11607_10
theorem atomReplay11607 : Numerics.SpanFeatureBounds (atomOwner ⟨11607,by decide⟩) (atomSpan ⟨11607,by decide⟩) (atomLeft ⟨11607,by decide⟩) (atomRight ⟨11607,by decide⟩) := by
  have hs : atomSpan ⟨11607,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11607,by decide⟩ = (⟨495108541,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11607,by decide⟩ = (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11607_0_0j0
  · exact n11607_0_0j1
  · exact n11607_0_0j2
  · exact n11607_0_0j3
  · exact n11607_0_0j4
  · exact n11607_0_0j5
  · exact n11607_0_0j6
  · exact n11607_0_0j7
  · exact n11607_0_0j8
  · exact n11607_0_0j9
  · exact n11607_0_0j10
private theorem n11608_0_0j0 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t0
private theorem n11608_0_0j1 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t1
private theorem n11608_0_0j2 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t2
private theorem n11608_0_0j3 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t3
private theorem n11608_0_0j5 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t5
private theorem n11608_0_0j6 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11608_0_0v (fun _ => activeSpan139) n11608_0_0t6
private theorem n11608_0_0j7 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t7
private theorem n11608_0_0j8 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t8
private theorem n11608_0_0j9 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11608_0_0v (by simp) n11608_0_0t9
private theorem n11608_0_0j4 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11608_valid endpointValue11609_valid endpointPass11608_4
private theorem n11608_0_0j10 : SpanFeatureComponent (atomOwner ⟨11608,by decide⟩) 139 (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) (⟨286531,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11608_valid endpointValue11609_valid endpointPass11608_10
theorem atomReplay11608 : Numerics.SpanFeatureBounds (atomOwner ⟨11608,by decide⟩) (atomSpan ⟨11608,by decide⟩) (atomLeft ⟨11608,by decide⟩) (atomRight ⟨11608,by decide⟩) := by
  have hs : atomSpan ⟨11608,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11608,by decide⟩ = (⟨3960936793,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11608,by decide⟩ = (⟨286531,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11608_0_0j0
  · exact n11608_0_0j1
  · exact n11608_0_0j2
  · exact n11608_0_0j3
  · exact n11608_0_0j4
  · exact n11608_0_0j5
  · exact n11608_0_0j6
  · exact n11608_0_0j7
  · exact n11608_0_0j8
  · exact n11608_0_0j9
  · exact n11608_0_0j10
private theorem n11609_0_0j0 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t0
private theorem n11609_0_0j1 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t1
private theorem n11609_0_0j2 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t2
private theorem n11609_0_0j3 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t3
private theorem n11609_0_0j5 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t5
private theorem n11609_0_0j6 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11609_0_0v (fun _ => activeSpan139) n11609_0_0t6
private theorem n11609_0_0j7 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t7
private theorem n11609_0_0j8 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t8
private theorem n11609_0_0j9 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11609_0_0v (by simp) n11609_0_0t9
private theorem n11609_0_0j4 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11609_valid endpointValue11610_valid endpointPass11609_4
private theorem n11609_0_0j10 : SpanFeatureComponent (atomOwner ⟨11609,by decide⟩) 139 (⟨286531,409600,by decide,by decide⟩ : ℚ) (⟨158442863,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11609_valid endpointValue11610_valid endpointPass11609_10
theorem atomReplay11609 : Numerics.SpanFeatureBounds (atomOwner ⟨11609,by decide⟩) (atomSpan ⟨11609,by decide⟩) (atomLeft ⟨11609,by decide⟩) (atomRight ⟨11609,by decide⟩) := by
  have hs : atomSpan ⟨11609,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11609,by decide⟩ = (⟨286531,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11609,by decide⟩ = (⟨158442863,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11609_0_0j0
  · exact n11609_0_0j1
  · exact n11609_0_0j2
  · exact n11609_0_0j3
  · exact n11609_0_0j4
  · exact n11609_0_0j5
  · exact n11609_0_0j6
  · exact n11609_0_0j7
  · exact n11609_0_0j8
  · exact n11609_0_0j9
  · exact n11609_0_0j10
private theorem n11610_0_0j0 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t0
private theorem n11610_0_0j1 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t1
private theorem n11610_0_0j2 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t2
private theorem n11610_0_0j3 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t3
private theorem n11610_0_0j5 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t5
private theorem n11610_0_0j6 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11610_0_0v (fun _ => activeSpan139) n11610_0_0t6
private theorem n11610_0_0j7 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t7
private theorem n11610_0_0j8 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t8
private theorem n11610_0_0j9 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11610_0_0v (by simp) n11610_0_0t9
private theorem n11610_0_0j4 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11610_valid endpointValue11611_valid endpointPass11610_4
private theorem n11610_0_0j10 : SpanFeatureComponent (atomOwner ⟨11610,by decide⟩) 139 (⟨158442863,226492416,by decide,by decide⟩ : ℚ) (⟨99028447,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11610_valid endpointValue11611_valid endpointPass11610_10
theorem atomReplay11610 : Numerics.SpanFeatureBounds (atomOwner ⟨11610,by decide⟩) (atomSpan ⟨11610,by decide⟩) (atomLeft ⟨11610,by decide⟩) (atomRight ⟨11610,by decide⟩) := by
  have hs : atomSpan ⟨11610,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11610,by decide⟩ = (⟨158442863,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11610,by decide⟩ = (⟨99028447,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11610_0_0j0
  · exact n11610_0_0j1
  · exact n11610_0_0j2
  · exact n11610_0_0j3
  · exact n11610_0_0j4
  · exact n11610_0_0j5
  · exact n11610_0_0j6
  · exact n11610_0_0j7
  · exact n11610_0_0j8
  · exact n11610_0_0j9
  · exact n11610_0_0j10
private theorem n11611_0_0j0 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t0
private theorem n11611_0_0j1 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t1
private theorem n11611_0_0j2 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t2
private theorem n11611_0_0j3 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t3
private theorem n11611_0_0j5 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t5
private theorem n11611_0_0j6 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11611_0_0v (fun _ => activeSpan139) n11611_0_0t6
private theorem n11611_0_0j7 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t7
private theorem n11611_0_0j8 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t8
private theorem n11611_0_0j9 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11611_0_0v (by simp) n11611_0_0t9
private theorem n11611_0_0j4 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11611_valid endpointValue11612_valid endpointPass11611_4
private theorem n11611_0_0j10 : SpanFeatureComponent (atomOwner ⟨11611,by decide⟩) 139 (⟨99028447,141557760,by decide,by decide⟩ : ℚ) (⟨146711239,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11611_valid endpointValue11612_valid endpointPass11611_10
theorem atomReplay11611 : Numerics.SpanFeatureBounds (atomOwner ⟨11611,by decide⟩) (atomSpan ⟨11611,by decide⟩) (atomLeft ⟨11611,by decide⟩) (atomRight ⟨11611,by decide⟩) := by
  have hs : atomSpan ⟨11611,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11611,by decide⟩ = (⟨99028447,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11611,by decide⟩ = (⟨146711239,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11611_0_0j0
  · exact n11611_0_0j1
  · exact n11611_0_0j2
  · exact n11611_0_0j3
  · exact n11611_0_0j4
  · exact n11611_0_0j5
  · exact n11611_0_0j6
  · exact n11611_0_0j7
  · exact n11611_0_0j8
  · exact n11611_0_0j9
  · exact n11611_0_0j10
private theorem n11612_0_0j0 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t0
private theorem n11612_0_0j1 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t1
private theorem n11612_0_0j2 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t2
private theorem n11612_0_0j3 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t3
private theorem n11612_0_0j5 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t5
private theorem n11612_0_0j6 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11612_0_0v (fun _ => activeSpan139) n11612_0_0t6
private theorem n11612_0_0j7 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t7
private theorem n11612_0_0j8 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t8
private theorem n11612_0_0j9 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11612_0_0v (by simp) n11612_0_0t9
private theorem n11612_0_0j4 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11612_valid endpointValue11613_valid endpointPass11612_4
private theorem n11612_0_0j10 : SpanFeatureComponent (atomOwner ⟨11612,by decide⟩) 139 (⟨146711239,209715200,by decide,by decide⟩ : ℚ) (⟨61894817,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11612_valid endpointValue11613_valid endpointPass11612_10
theorem atomReplay11612 : Numerics.SpanFeatureBounds (atomOwner ⟨11612,by decide⟩) (atomSpan ⟨11612,by decide⟩) (atomLeft ⟨11612,by decide⟩) (atomRight ⟨11612,by decide⟩) := by
  have hs : atomSpan ⟨11612,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11612,by decide⟩ = (⟨146711239,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11612,by decide⟩ = (⟨61894817,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11612_0_0j0
  · exact n11612_0_0j1
  · exact n11612_0_0j2
  · exact n11612_0_0j3
  · exact n11612_0_0j4
  · exact n11612_0_0j5
  · exact n11612_0_0j6
  · exact n11612_0_0j7
  · exact n11612_0_0j8
  · exact n11612_0_0j9
  · exact n11612_0_0j10
private theorem n11613_0_0j0 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t0
private theorem n11613_0_0j1 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t1
private theorem n11613_0_0j2 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t2
private theorem n11613_0_0j3 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t3
private theorem n11613_0_0j5 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t5
private theorem n11613_0_0j6 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11613_0_0v (fun _ => activeSpan139) n11613_0_0t6
private theorem n11613_0_0j7 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t7
private theorem n11613_0_0j8 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t8
private theorem n11613_0_0j9 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11613_0_0v (by simp) n11613_0_0t9
private theorem n11613_0_0j4 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11613_valid endpointValue11614_valid endpointPass11613_4
private theorem n11613_0_0j10 : SpanFeatureComponent (atomOwner ⟨11613,by decide⟩) 139 (⟨61894817,88473600,by decide,by decide⟩ : ℚ) (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11613_valid endpointValue11614_valid endpointPass11613_10
theorem atomReplay11613 : Numerics.SpanFeatureBounds (atomOwner ⟨11613,by decide⟩) (atomSpan ⟨11613,by decide⟩) (atomLeft ⟨11613,by decide⟩) (atomRight ⟨11613,by decide⟩) := by
  have hs : atomSpan ⟨11613,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11613,by decide⟩ = (⟨61894817,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11613,by decide⟩ = (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11613_0_0j0
  · exact n11613_0_0j1
  · exact n11613_0_0j2
  · exact n11613_0_0j3
  · exact n11613_0_0j4
  · exact n11613_0_0j5
  · exact n11613_0_0j6
  · exact n11613_0_0j7
  · exact n11613_0_0j8
  · exact n11613_0_0j9
  · exact n11613_0_0j10
private theorem n11614_0_0j0 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t0
private theorem n11614_0_0j1 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t1
private theorem n11614_0_0j2 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t2
private theorem n11614_0_0j3 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t3
private theorem n11614_0_0j5 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t5
private theorem n11614_0_0j6 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11614_0_0v (fun _ => activeSpan139) n11614_0_0t6
private theorem n11614_0_0j7 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t7
private theorem n11614_0_0j8 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t8
private theorem n11614_0_0j9 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11614_0_0v (by simp) n11614_0_0t9
private theorem n11614_0_0j4 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11614_valid endpointValue11615_valid endpointPass11614_4
private theorem n11614_0_0j10 : SpanFeatureComponent (atomOwner ⟨11614,by decide⟩) 139 (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) (⟨3667959,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11614_valid endpointValue11615_valid endpointPass11614_10
theorem atomReplay11614 : Numerics.SpanFeatureBounds (atomOwner ⟨11614,by decide⟩) (atomSpan ⟨11614,by decide⟩) (atomLeft ⟨11614,by decide⟩) (atomRight ⟨11614,by decide⟩) := by
  have hs : atomSpan ⟨11614,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11614,by decide⟩ = (⟨3961332379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11614,by decide⟩ = (⟨3667959,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11614_0_0j0
  · exact n11614_0_0j1
  · exact n11614_0_0j2
  · exact n11614_0_0j3
  · exact n11614_0_0j4
  · exact n11614_0_0j5
  · exact n11614_0_0j6
  · exact n11614_0_0j7
  · exact n11614_0_0j8
  · exact n11614_0_0j9
  · exact n11614_0_0j10
private theorem n11615_0_0j0 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t0
private theorem n11615_0_0j1 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t1
private theorem n11615_0_0j2 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t2
private theorem n11615_0_0j3 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t3
private theorem n11615_0_0j5 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t5
private theorem n11615_0_0j6 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11615_0_0v (fun _ => activeSpan139) n11615_0_0t6
private theorem n11615_0_0j7 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t7
private theorem n11615_0_0j8 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t8
private theorem n11615_0_0j9 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11615_0_0v (by simp) n11615_0_0t9
private theorem n11615_0_0j4 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11615_valid endpointValue11616_valid endpointPass11615_4
private theorem n11615_0_0j10 : SpanFeatureComponent (atomOwner ⟨11615,by decide⟩) 139 (⟨3667959,5242880,by decide,by decide⟩ : ℚ) (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11615_valid endpointValue11616_valid endpointPass11615_10
theorem atomReplay11615 : Numerics.SpanFeatureBounds (atomOwner ⟨11615,by decide⟩) (atomSpan ⟨11615,by decide⟩) (atomLeft ⟨11615,by decide⟩) (atomRight ⟨11615,by decide⟩) := by
  have hs : atomSpan ⟨11615,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11615,by decide⟩ = (⟨3667959,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11615,by decide⟩ = (⟨792291661,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11615_0_0j0
  · exact n11615_0_0j1
  · exact n11615_0_0j2
  · exact n11615_0_0j3
  · exact n11615_0_0j4
  · exact n11615_0_0j5
  · exact n11615_0_0j6
  · exact n11615_0_0j7
  · exact n11615_0_0j8
  · exact n11615_0_0j9
  · exact n11615_0_0j10

theorem replayPart362 : CoversIndices AtomReplayed 11584 11616 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11584 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11584
  · intro h
    exact atomReplay11585
  · intro h
    exact atomReplay11586
  · intro h
    exact atomReplay11587
  · intro h
    exact atomReplay11588
  · intro h
    exact atomReplay11589
  · intro h
    exact atomReplay11590
  · intro h
    exact atomReplay11591
  · intro h
    exact atomReplay11592
  · intro h
    exact atomReplay11593
  · intro h
    exact atomReplay11594
  · intro h
    exact atomReplay11595
  · intro h
    exact atomReplay11596
  · intro h
    exact atomReplay11597
  · intro h
    exact atomReplay11598
  · intro h
    exact atomReplay11599
  · intro h
    exact atomReplay11600
  · intro h
    exact atomReplay11601
  · intro h
    exact atomReplay11602
  · intro h
    exact atomReplay11603
  · intro h
    exact atomReplay11604
  · intro h
    exact atomReplay11605
  · intro h
    exact atomReplay11606
  · intro h
    exact atomReplay11607
  · intro h
    exact atomReplay11608
  · intro h
    exact atomReplay11609
  · intro h
    exact atomReplay11610
  · intro h
    exact atomReplay11611
  · intro h
    exact atomReplay11612
  · intro h
    exact atomReplay11613
  · intro h
    exact atomReplay11614
  · intro h
    exact atomReplay11615
end Frankl.CertificateFeature
