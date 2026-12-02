import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part368
import Frankl.CertificateFeatureReplay.Part366
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11776_0_0j0 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t0
private theorem n11776_0_0j1 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t1
private theorem n11776_0_0j2 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t2
private theorem n11776_0_0j3 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t3
private theorem n11776_0_0j5 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t5
private theorem n11776_0_0j6 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11776_0_0v (fun _ => activeSpan140) n11776_0_0t6
private theorem n11776_0_0j7 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t7
private theorem n11776_0_0j8 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t8
private theorem n11776_0_0j9 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11776_0_0v (by simp) n11776_0_0t9
private theorem n11776_0_0j4 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11776_valid endpointValue11777_valid endpointPass11776_4
private theorem n11776_0_0j10 : SpanFeatureComponent (atomOwner ⟨11776,by decide⟩) 140 (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11776_valid endpointValue11777_valid endpointPass11776_10
theorem atomReplay11776 : Numerics.SpanFeatureBounds (atomOwner ⟨11776,by decide⟩) (atomSpan ⟨11776,by decide⟩) (atomLeft ⟨11776,by decide⟩) (atomRight ⟨11776,by decide⟩) := by
  have hs : atomSpan ⟨11776,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11776,by decide⟩ = (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11776,by decide⟩ = (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11776_0_0j0
  · exact n11776_0_0j1
  · exact n11776_0_0j2
  · exact n11776_0_0j3
  · exact n11776_0_0j4
  · exact n11776_0_0j5
  · exact n11776_0_0j6
  · exact n11776_0_0j7
  · exact n11776_0_0j8
  · exact n11776_0_0j9
  · exact n11776_0_0j10
private theorem n11777_0_0j0 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t0
private theorem n11777_0_0j1 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t1
private theorem n11777_0_0j2 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t2
private theorem n11777_0_0j3 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t3
private theorem n11777_0_0j5 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t5
private theorem n11777_0_0j6 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11777_0_0v (fun _ => activeSpan140) n11777_0_0t6
private theorem n11777_0_0j7 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t7
private theorem n11777_0_0j8 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t8
private theorem n11777_0_0j9 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11777_0_0v (by simp) n11777_0_0t9
private theorem n11777_0_0j4 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11777_valid endpointValue11778_valid endpointPass11777_4
private theorem n11777_0_0j10 : SpanFeatureComponent (atomOwner ⟨11777,by decide⟩) 140 (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) (⟨897,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11777_valid endpointValue11778_valid endpointPass11777_10
theorem atomReplay11777 : Numerics.SpanFeatureBounds (atomOwner ⟨11777,by decide⟩) (atomSpan ⟨11777,by decide⟩) (atomLeft ⟨11777,by decide⟩) (atomRight ⟨11777,by decide⟩) := by
  have hs : atomSpan ⟨11777,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11777,by decide⟩ = (⟨31743996481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11777,by decide⟩ = (⟨897,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11777_0_0j0
  · exact n11777_0_0j1
  · exact n11777_0_0j2
  · exact n11777_0_0j3
  · exact n11777_0_0j4
  · exact n11777_0_0j5
  · exact n11777_0_0j6
  · exact n11777_0_0j7
  · exact n11777_0_0j8
  · exact n11777_0_0j9
  · exact n11777_0_0j10
private theorem n11778_0_0j0 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t0
private theorem n11778_0_0j1 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t1
private theorem n11778_0_0j2 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t2
private theorem n11778_0_0j3 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t3
private theorem n11778_0_0j5 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t5
private theorem n11778_0_0j6 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11778_0_0v (fun _ => activeSpan140) n11778_0_0t6
private theorem n11778_0_0j7 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t7
private theorem n11778_0_0j8 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t8
private theorem n11778_0_0j9 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11778_0_0v (by simp) n11778_0_0t9
private theorem n11778_0_0j4 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11778_valid endpointValue11779_valid endpointPass11778_4
private theorem n11778_0_0j10 : SpanFeatureComponent (atomOwner ⟨11778,by decide⟩) 140 (⟨897,1280,by decide,by decide⟩ : ℚ) (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11778_valid endpointValue11779_valid endpointPass11778_10
theorem atomReplay11778 : Numerics.SpanFeatureBounds (atomOwner ⟨11778,by decide⟩) (atomSpan ⟨11778,by decide⟩) (atomLeft ⟨11778,by decide⟩) (atomRight ⟨11778,by decide⟩) := by
  have hs : atomSpan ⟨11778,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11778,by decide⟩ = (⟨897,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11778,by decide⟩ = (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11778_0_0j0
  · exact n11778_0_0j1
  · exact n11778_0_0j2
  · exact n11778_0_0j3
  · exact n11778_0_0j4
  · exact n11778_0_0j5
  · exact n11778_0_0j6
  · exact n11778_0_0j7
  · exact n11778_0_0j8
  · exact n11778_0_0j9
  · exact n11778_0_0j10
private theorem n11779_0_0j0 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t0
private theorem n11779_0_0j1 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t1
private theorem n11779_0_0j2 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t2
private theorem n11779_0_0j3 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t3
private theorem n11779_0_0j5 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t5
private theorem n11779_0_0j6 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11779_0_0v (fun _ => activeSpan140) n11779_0_0t6
private theorem n11779_0_0j7 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t7
private theorem n11779_0_0j8 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t8
private theorem n11779_0_0j9 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11779_0_0v (by simp) n11779_0_0t9
private theorem n11779_0_0j4 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11779_valid endpointValue11780_valid endpointPass11779_4
private theorem n11779_0_0j10 : SpanFeatureComponent (atomOwner ⟨11779,by decide⟩) 140 (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11779_valid endpointValue11780_valid endpointPass11779_10
theorem atomReplay11779 : Numerics.SpanFeatureBounds (atomOwner ⟨11779,by decide⟩) (atomSpan ⟨11779,by decide⟩) (atomLeft ⟨11779,by decide⟩) (atomRight ⟨11779,by decide⟩) := by
  have hs : atomSpan ⟨11779,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11779,by decide⟩ = (⟨31744660031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11779,by decide⟩ = (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11779_0_0j0
  · exact n11779_0_0j1
  · exact n11779_0_0j2
  · exact n11779_0_0j3
  · exact n11779_0_0j4
  · exact n11779_0_0j5
  · exact n11779_0_0j6
  · exact n11779_0_0j7
  · exact n11779_0_0j8
  · exact n11779_0_0j9
  · exact n11779_0_0j10
private theorem n11780_0_0j0 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t0
private theorem n11780_0_0j1 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t1
private theorem n11780_0_0j2 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t2
private theorem n11780_0_0j3 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t3
private theorem n11780_0_0j5 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t5
private theorem n11780_0_0j6 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11780_0_0v (fun _ => activeSpan140) n11780_0_0t6
private theorem n11780_0_0j7 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t7
private theorem n11780_0_0j8 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t8
private theorem n11780_0_0j9 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11780_0_0v (by simp) n11780_0_0t9
private theorem n11780_0_0j4 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11780_valid endpointValue11781_valid endpointPass11780_4
private theorem n11780_0_0j10 : SpanFeatureComponent (atomOwner ⟨11780,by decide⟩) 140 (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) (⟨235150579,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11780_valid endpointValue11781_valid endpointPass11780_10
theorem atomReplay11780 : Numerics.SpanFeatureBounds (atomOwner ⟨11780,by decide⟩) (atomSpan ⟨11780,by decide⟩) (atomLeft ⟨11780,by decide⟩) (atomRight ⟨11780,by decide⟩) := by
  have hs : atomSpan ⟨11780,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11780,by decide⟩ = (⟨3968124191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11780,by decide⟩ = (⟨235150579,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11780_0_0j0
  · exact n11780_0_0j1
  · exact n11780_0_0j2
  · exact n11780_0_0j3
  · exact n11780_0_0j4
  · exact n11780_0_0j5
  · exact n11780_0_0j6
  · exact n11780_0_0j7
  · exact n11780_0_0j8
  · exact n11780_0_0j9
  · exact n11780_0_0j10
private theorem n11781_0_0j0 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t0
private theorem n11781_0_0j1 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t1
private theorem n11781_0_0j2 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t2
private theorem n11781_0_0j3 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t3
private theorem n11781_0_0j5 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t5
private theorem n11781_0_0j6 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11781_0_0v (fun _ => activeSpan140) n11781_0_0t6
private theorem n11781_0_0j7 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t7
private theorem n11781_0_0j8 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t8
private theorem n11781_0_0j9 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11781_0_0v (by simp) n11781_0_0t9
private theorem n11781_0_0j4 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11781_valid endpointValue11782_valid endpointPass11781_4
private theorem n11781_0_0j10 : SpanFeatureComponent (atomOwner ⟨11781,by decide⟩) 140 (⟨235150579,335544320,by decide,by decide⟩ : ℚ) (⟨496025999,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11781_valid endpointValue11782_valid endpointPass11781_10
theorem atomReplay11781 : Numerics.SpanFeatureBounds (atomOwner ⟨11781,by decide⟩) (atomSpan ⟨11781,by decide⟩) (atomLeft ⟨11781,by decide⟩) (atomRight ⟨11781,by decide⟩) := by
  have hs : atomSpan ⟨11781,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11781,by decide⟩ = (⟨235150579,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11781,by decide⟩ = (⟨496025999,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11781_0_0j0
  · exact n11781_0_0j1
  · exact n11781_0_0j2
  · exact n11781_0_0j3
  · exact n11781_0_0j4
  · exact n11781_0_0j5
  · exact n11781_0_0j6
  · exact n11781_0_0j7
  · exact n11781_0_0j8
  · exact n11781_0_0j9
  · exact n11781_0_0j10
private theorem n11782_0_0j0 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t0
private theorem n11782_0_0j1 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t1
private theorem n11782_0_0j2 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t2
private theorem n11782_0_0j3 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t3
private theorem n11782_0_0j5 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t5
private theorem n11782_0_0j6 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11782_0_0v (fun _ => activeSpan140) n11782_0_0t6
private theorem n11782_0_0j7 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t7
private theorem n11782_0_0j8 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t8
private theorem n11782_0_0j9 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11782_0_0v (by simp) n11782_0_0t9
private theorem n11782_0_0j4 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11782_valid endpointValue11783_valid endpointPass11782_4
private theorem n11782_0_0j10 : SpanFeatureComponent (atomOwner ⟨11782,by decide⟩) 140 (⟨496025999,707788800,by decide,by decide⟩ : ℚ) (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11782_valid endpointValue11783_valid endpointPass11782_10
theorem atomReplay11782 : Numerics.SpanFeatureBounds (atomOwner ⟨11782,by decide⟩) (atomSpan ⟨11782,by decide⟩) (atomLeft ⟨11782,by decide⟩) (atomRight ⟨11782,by decide⟩) := by
  have hs : atomSpan ⟨11782,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11782,by decide⟩ = (⟨496025999,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11782,by decide⟩ = (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11782_0_0j0
  · exact n11782_0_0j1
  · exact n11782_0_0j2
  · exact n11782_0_0j3
  · exact n11782_0_0j4
  · exact n11782_0_0j5
  · exact n11782_0_0j6
  · exact n11782_0_0j7
  · exact n11782_0_0j8
  · exact n11782_0_0j9
  · exact n11782_0_0j10
private theorem n11783_0_0j0 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t0
private theorem n11783_0_0j1 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t1
private theorem n11783_0_0j2 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t2
private theorem n11783_0_0j3 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t3
private theorem n11783_0_0j5 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t5
private theorem n11783_0_0j6 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11783_0_0v (fun _ => activeSpan140) n11783_0_0t6
private theorem n11783_0_0j7 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t7
private theorem n11783_0_0j8 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t8
private theorem n11783_0_0j9 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11783_0_0v (by simp) n11783_0_0t9
private theorem n11783_0_0j4 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11783_valid endpointValue11784_valid endpointPass11783_4
private theorem n11783_0_0j10 : SpanFeatureComponent (atomOwner ⟨11783,by decide⟩) 140 (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) (⟨146973791,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11783_valid endpointValue11784_valid endpointPass11783_10
theorem atomReplay11783 : Numerics.SpanFeatureBounds (atomOwner ⟨11783,by decide⟩) (atomSpan ⟨11783,by decide⟩) (atomLeft ⟨11783,by decide⟩) (atomRight ⟨11783,by decide⟩) := by
  have hs : atomSpan ⟨11783,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11783,by decide⟩ = (⟨6349200167,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11783,by decide⟩ = (⟨146973791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11783_0_0j0
  · exact n11783_0_0j1
  · exact n11783_0_0j2
  · exact n11783_0_0j3
  · exact n11783_0_0j4
  · exact n11783_0_0j5
  · exact n11783_0_0j6
  · exact n11783_0_0j7
  · exact n11783_0_0j8
  · exact n11783_0_0j9
  · exact n11783_0_0j10
private theorem n11784_0_0j0 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t0
private theorem n11784_0_0j1 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t1
private theorem n11784_0_0j2 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t2
private theorem n11784_0_0j3 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t3
private theorem n11784_0_0j5 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t5
private theorem n11784_0_0j6 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11784_0_0v (fun _ => activeSpan140) n11784_0_0t6
private theorem n11784_0_0j7 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t7
private theorem n11784_0_0j8 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t8
private theorem n11784_0_0j9 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11784_0_0v (by simp) n11784_0_0t9
private theorem n11784_0_0j4 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11784_valid endpointValue11785_valid endpointPass11784_4
private theorem n11784_0_0j10 : SpanFeatureComponent (atomOwner ⟨11784,by decide⟩) 140 (⟨146973791,209715200,by decide,by decide⟩ : ℚ) (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11784_valid endpointValue11785_valid endpointPass11784_10
theorem atomReplay11784 : Numerics.SpanFeatureBounds (atomOwner ⟨11784,by decide⟩) (atomSpan ⟨11784,by decide⟩) (atomLeft ⟨11784,by decide⟩) (atomRight ⟨11784,by decide⟩) := by
  have hs : atomSpan ⟨11784,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11784,by decide⟩ = (⟨146973791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11784,by decide⟩ = (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11784_0_0j0
  · exact n11784_0_0j1
  · exact n11784_0_0j2
  · exact n11784_0_0j3
  · exact n11784_0_0j4
  · exact n11784_0_0j5
  · exact n11784_0_0j6
  · exact n11784_0_0j7
  · exact n11784_0_0j8
  · exact n11784_0_0j9
  · exact n11784_0_0j10
private theorem n11785_0_0j0 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t0
private theorem n11785_0_0j1 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t1
private theorem n11785_0_0j2 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t2
private theorem n11785_0_0j3 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t3
private theorem n11785_0_0j5 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t5
private theorem n11785_0_0j6 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11785_0_0v (fun _ => activeSpan140) n11785_0_0t6
private theorem n11785_0_0j7 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t7
private theorem n11785_0_0j8 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t8
private theorem n11785_0_0j9 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11785_0_0v (by simp) n11785_0_0t9
private theorem n11785_0_0j4 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11785_valid endpointValue11786_valid endpointPass11785_4
private theorem n11785_0_0j10 : SpanFeatureComponent (atomOwner ⟨11785,by decide⟩) 140 (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) (⟨12401179,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11785_valid endpointValue11786_valid endpointPass11785_10
theorem atomReplay11785 : Numerics.SpanFeatureBounds (atomOwner ⟨11785,by decide⟩) (atomSpan ⟨11785,by decide⟩) (atomLeft ⟨11785,by decide⟩) (atomRight ⟨11785,by decide⟩) := by
  have hs : atomSpan ⟨11785,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11785,by decide⟩ = (⟨31746677993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11785,by decide⟩ = (⟨12401179,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11785_0_0j0
  · exact n11785_0_0j1
  · exact n11785_0_0j2
  · exact n11785_0_0j3
  · exact n11785_0_0j4
  · exact n11785_0_0j5
  · exact n11785_0_0j6
  · exact n11785_0_0j7
  · exact n11785_0_0j8
  · exact n11785_0_0j9
  · exact n11785_0_0j10
private theorem n11786_0_0j0 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t0
private theorem n11786_0_0j1 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t1
private theorem n11786_0_0j2 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t2
private theorem n11786_0_0j3 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t3
private theorem n11786_0_0j5 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t5
private theorem n11786_0_0j6 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11786_0_0v (fun _ => activeSpan140) n11786_0_0t6
private theorem n11786_0_0j7 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t7
private theorem n11786_0_0j8 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t8
private theorem n11786_0_0j9 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11786_0_0v (by simp) n11786_0_0t9
private theorem n11786_0_0j4 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11786_valid endpointValue11787_valid endpointPass11786_4
private theorem n11786_0_0j10 : SpanFeatureComponent (atomOwner ⟨11786,by decide⟩) 140 (⟨12401179,17694720,by decide,by decide⟩ : ℚ) (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11786_valid endpointValue11787_valid endpointPass11786_10
theorem atomReplay11786 : Numerics.SpanFeatureBounds (atomOwner ⟨11786,by decide⟩) (atomSpan ⟨11786,by decide⟩) (atomLeft ⟨11786,by decide⟩) (atomRight ⟨11786,by decide⟩) := by
  have hs : atomSpan ⟨11786,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11786,by decide⟩ = (⟨12401179,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11786,by decide⟩ = (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11786_0_0j0
  · exact n11786_0_0j1
  · exact n11786_0_0j2
  · exact n11786_0_0j3
  · exact n11786_0_0j4
  · exact n11786_0_0j5
  · exact n11786_0_0j6
  · exact n11786_0_0j7
  · exact n11786_0_0j8
  · exact n11786_0_0j9
  · exact n11786_0_0j10
private theorem n11787_0_0j0 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t0
private theorem n11787_0_0j1 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t1
private theorem n11787_0_0j2 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t2
private theorem n11787_0_0j3 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t3
private theorem n11787_0_0j5 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t5
private theorem n11787_0_0j6 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11787_0_0v (fun _ => activeSpan140) n11787_0_0t6
private theorem n11787_0_0j7 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t7
private theorem n11787_0_0j8 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t8
private theorem n11787_0_0j9 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11787_0_0v (by simp) n11787_0_0t9
private theorem n11787_0_0j4 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11787_valid endpointValue11788_valid endpointPass11787_4
private theorem n11787_0_0j10 : SpanFeatureComponent (atomOwner ⟨11787,by decide⟩) 140 (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11787_valid endpointValue11788_valid endpointPass11787_10
theorem atomReplay11787 : Numerics.SpanFeatureBounds (atomOwner ⟨11787,by decide⟩) (atomSpan ⟨11787,by decide⟩) (atomLeft ⟨11787,by decide⟩) (atomRight ⟨11787,by decide⟩) := by
  have hs : atomSpan ⟨11787,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11787,by decide⟩ = (⟨1175828133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11787,by decide⟩ = (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11787_0_0j0
  · exact n11787_0_0j1
  · exact n11787_0_0j2
  · exact n11787_0_0j3
  · exact n11787_0_0j4
  · exact n11787_0_0j5
  · exact n11787_0_0j6
  · exact n11787_0_0j7
  · exact n11787_0_0j8
  · exact n11787_0_0j9
  · exact n11787_0_0j10
private theorem n11788_0_0j0 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t0
private theorem n11788_0_0j1 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t1
private theorem n11788_0_0j2 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t2
private theorem n11788_0_0j3 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t3
private theorem n11788_0_0j5 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t5
private theorem n11788_0_0j6 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11788_0_0v (fun _ => activeSpan140) n11788_0_0t6
private theorem n11788_0_0j7 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t7
private theorem n11788_0_0j8 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t8
private theorem n11788_0_0j9 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11788_0_0v (by simp) n11788_0_0t9
private theorem n11788_0_0j4 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11788_valid endpointValue11789_valid endpointPass11788_4
private theorem n11788_0_0j10 : SpanFeatureComponent (atomOwner ⟨11788,by decide⟩) 140 (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11788_valid endpointValue11789_valid endpointPass11788_10
theorem atomReplay11788 : Numerics.SpanFeatureBounds (atomOwner ⟨11788,by decide⟩) (atomSpan ⟨11788,by decide⟩) (atomLeft ⟨11788,by decide⟩) (atomRight ⟨11788,by decide⟩) := by
  have hs : atomSpan ⟨11788,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11788,by decide⟩ = (⟨793692551,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11788,by decide⟩ = (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11788_0_0j0
  · exact n11788_0_0j1
  · exact n11788_0_0j2
  · exact n11788_0_0j3
  · exact n11788_0_0j4
  · exact n11788_0_0j5
  · exact n11788_0_0j6
  · exact n11788_0_0j7
  · exact n11788_0_0j8
  · exact n11788_0_0j9
  · exact n11788_0_0j10
private theorem n11789_0_0j0 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t0
private theorem n11789_0_0j1 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t1
private theorem n11789_0_0j2 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t2
private theorem n11789_0_0j3 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t3
private theorem n11789_0_0j5 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t5
private theorem n11789_0_0j6 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11789_0_0v (fun _ => activeSpan140) n11789_0_0t6
private theorem n11789_0_0j7 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t7
private theorem n11789_0_0j8 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t8
private theorem n11789_0_0j9 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11789_0_0v (by simp) n11789_0_0t9
private theorem n11789_0_0j4 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11789_valid endpointValue11790_valid endpointPass11789_4
private theorem n11789_0_0j10 : SpanFeatureComponent (atomOwner ⟨11789,by decide⟩) 140 (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) (⟨18372911,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11789_valid endpointValue11790_valid endpointPass11789_10
theorem atomReplay11789 : Numerics.SpanFeatureBounds (atomOwner ⟨11789,by decide⟩) (atomSpan ⟨11789,by decide⟩) (atomLeft ⟨11789,by decide⟩) (atomRight ⟨11789,by decide⟩) := by
  have hs : atomSpan ⟨11789,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11789,by decide⟩ = (⟨31748045581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11789,by decide⟩ = (⟨18372911,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11789_0_0j0
  · exact n11789_0_0j1
  · exact n11789_0_0j2
  · exact n11789_0_0j3
  · exact n11789_0_0j4
  · exact n11789_0_0j5
  · exact n11789_0_0j6
  · exact n11789_0_0j7
  · exact n11789_0_0j8
  · exact n11789_0_0j9
  · exact n11789_0_0j10
private theorem n11790_0_0j0 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t0
private theorem n11790_0_0j1 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t1
private theorem n11790_0_0j2 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t2
private theorem n11790_0_0j3 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t3
private theorem n11790_0_0j5 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t5
private theorem n11790_0_0j6 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11790_0_0v (fun _ => activeSpan140) n11790_0_0t6
private theorem n11790_0_0j7 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t7
private theorem n11790_0_0j8 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t8
private theorem n11790_0_0j9 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11790_0_0v (by simp) n11790_0_0t9
private theorem n11790_0_0j4 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11790_valid endpointValue11791_valid endpointPass11790_4
private theorem n11790_0_0j10 : SpanFeatureComponent (atomOwner ⟨11790,by decide⟩) 140 (⟨18372911,26214400,by decide,by decide⟩ : ℚ) (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11790_valid endpointValue11791_valid endpointPass11790_10
theorem atomReplay11790 : Numerics.SpanFeatureBounds (atomOwner ⟨11790,by decide⟩) (atomSpan ⟨11790,by decide⟩) (atomLeft ⟨11790,by decide⟩) (atomRight ⟨11790,by decide⟩) := by
  have hs : atomSpan ⟨11790,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11790,by decide⟩ = (⟨18372911,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11790,by decide⟩ = (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11790_0_0j0
  · exact n11790_0_0j1
  · exact n11790_0_0j2
  · exact n11790_0_0j3
  · exact n11790_0_0j4
  · exact n11790_0_0j5
  · exact n11790_0_0j6
  · exact n11790_0_0j7
  · exact n11790_0_0j8
  · exact n11790_0_0j9
  · exact n11790_0_0j10
private theorem n11791_0_0j0 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t0
private theorem n11791_0_0j1 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t1
private theorem n11791_0_0j2 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t2
private theorem n11791_0_0j3 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t3
private theorem n11791_0_0j5 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t5
private theorem n11791_0_0j6 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11791_0_0v (fun _ => activeSpan140) n11791_0_0t6
private theorem n11791_0_0j7 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t7
private theorem n11791_0_0j8 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t8
private theorem n11791_0_0j9 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11791_0_0v (by simp) n11791_0_0t9
private theorem n11791_0_0j4 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11791_valid endpointValue11792_valid endpointPass11791_4
private theorem n11791_0_0j10 : SpanFeatureComponent (atomOwner ⟨11791,by decide⟩) 140 (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11791_valid endpointValue11792_valid endpointPass11791_10
theorem atomReplay11791 : Numerics.SpanFeatureBounds (atomOwner ⟨11791,by decide⟩) (atomSpan ⟨11791,by decide⟩) (atomLeft ⟨11791,by decide⟩) (atomRight ⟨11791,by decide⟩) := by
  have hs : atomSpan ⟨11791,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11791,by decide⟩ = (⟨6349747183,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11791,by decide⟩ = (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11791_0_0j0
  · exact n11791_0_0j1
  · exact n11791_0_0j2
  · exact n11791_0_0j3
  · exact n11791_0_0j4
  · exact n11791_0_0j5
  · exact n11791_0_0j6
  · exact n11791_0_0j7
  · exact n11791_0_0j8
  · exact n11791_0_0j9
  · exact n11791_0_0j10
private theorem n11792_0_0j0 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t0
private theorem n11792_0_0j1 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t1
private theorem n11792_0_0j2 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t2
private theorem n11792_0_0j3 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t3
private theorem n11792_0_0j5 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t5
private theorem n11792_0_0j6 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11792_0_0v (fun _ => activeSpan140) n11792_0_0t6
private theorem n11792_0_0j7 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t7
private theorem n11792_0_0j8 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t8
private theorem n11792_0_0j9 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11792_0_0v (by simp) n11792_0_0t9
private theorem n11792_0_0j4 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11792_valid endpointValue11793_valid endpointPass11792_4
private theorem n11792_0_0j10 : SpanFeatureComponent (atomOwner ⟨11792,by decide⟩) 140 (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) (⟨235180967,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11792_valid endpointValue11793_valid endpointPass11792_10
theorem atomReplay11792 : Numerics.SpanFeatureBounds (atomOwner ⟨11792,by decide⟩) (atomSpan ⟨11792,by decide⟩) (atomLeft ⟨11792,by decide⟩) (atomRight ⟨11792,by decide⟩) := by
  have hs : atomSpan ⟨11792,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11792,by decide⟩ = (⟨3968635337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11792,by decide⟩ = (⟨235180967,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11792_0_0j0
  · exact n11792_0_0j1
  · exact n11792_0_0j2
  · exact n11792_0_0j3
  · exact n11792_0_0j4
  · exact n11792_0_0j5
  · exact n11792_0_0j6
  · exact n11792_0_0j7
  · exact n11792_0_0j8
  · exact n11792_0_0j9
  · exact n11792_0_0j10
private theorem n11793_0_0j0 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t0
private theorem n11793_0_0j1 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t1
private theorem n11793_0_0j2 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t2
private theorem n11793_0_0j3 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t3
private theorem n11793_0_0j5 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t5
private theorem n11793_0_0j6 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11793_0_0v (fun _ => activeSpan140) n11793_0_0t6
private theorem n11793_0_0j7 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t7
private theorem n11793_0_0j8 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t8
private theorem n11793_0_0j9 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11793_0_0v (by simp) n11793_0_0t9
private theorem n11793_0_0j4 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11793_valid endpointValue11794_valid endpointPass11793_4
private theorem n11793_0_0j10 : SpanFeatureComponent (atomOwner ⟨11793,by decide⟩) 140 (⟨235180967,335544320,by decide,by decide⟩ : ℚ) (⟨7751411,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11793_valid endpointValue11794_valid endpointPass11793_10
theorem atomReplay11793 : Numerics.SpanFeatureBounds (atomOwner ⟨11793,by decide⟩) (atomSpan ⟨11793,by decide⟩) (atomLeft ⟨11793,by decide⟩) (atomRight ⟨11793,by decide⟩) := by
  have hs : atomSpan ⟨11793,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11793,by decide⟩ = (⟨235180967,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11793,by decide⟩ = (⟨7751411,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11793_0_0j0
  · exact n11793_0_0j1
  · exact n11793_0_0j2
  · exact n11793_0_0j3
  · exact n11793_0_0j4
  · exact n11793_0_0j5
  · exact n11793_0_0j6
  · exact n11793_0_0j7
  · exact n11793_0_0j8
  · exact n11793_0_0j9
  · exact n11793_0_0j10
private theorem n11794_0_0j0 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t0
private theorem n11794_0_0j1 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t1
private theorem n11794_0_0j2 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t2
private theorem n11794_0_0j3 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t3
private theorem n11794_0_0j5 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t5
private theorem n11794_0_0j6 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11794_0_0v (fun _ => activeSpan140) n11794_0_0t6
private theorem n11794_0_0j7 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t7
private theorem n11794_0_0j8 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t8
private theorem n11794_0_0j9 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11794_0_0v (by simp) n11794_0_0t9
private theorem n11794_0_0j4 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11794_valid endpointValue11795_valid endpointPass11794_4
private theorem n11794_0_0j10 : SpanFeatureComponent (atomOwner ⟨11794,by decide⟩) 140 (⟨7751411,11059200,by decide,by decide⟩ : ℚ) (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11794_valid endpointValue11795_valid endpointPass11794_10
theorem atomReplay11794 : Numerics.SpanFeatureBounds (atomOwner ⟨11794,by decide⟩) (atomSpan ⟨11794,by decide⟩) (atomLeft ⟨11794,by decide⟩) (atomRight ⟨11794,by decide⟩) := by
  have hs : atomSpan ⟨11794,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11794,by decide⟩ = (⟨7751411,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11794,by decide⟩ = (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11794_0_0j0
  · exact n11794_0_0j1
  · exact n11794_0_0j2
  · exact n11794_0_0j3
  · exact n11794_0_0j4
  · exact n11794_0_0j5
  · exact n11794_0_0j6
  · exact n11794_0_0j7
  · exact n11794_0_0j8
  · exact n11794_0_0j9
  · exact n11794_0_0j10
private theorem n11795_0_0j0 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t0
private theorem n11795_0_0j1 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t1
private theorem n11795_0_0j2 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t2
private theorem n11795_0_0j3 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t3
private theorem n11795_0_0j5 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t5
private theorem n11795_0_0j6 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11795_0_0v (fun _ => activeSpan140) n11795_0_0t6
private theorem n11795_0_0j7 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t7
private theorem n11795_0_0j8 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t8
private theorem n11795_0_0j9 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11795_0_0v (by simp) n11795_0_0t9
private theorem n11795_0_0j4 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11795_valid endpointValue11796_valid endpointPass11795_4
private theorem n11795_0_0j10 : SpanFeatureComponent (atomOwner ⟨11795,by decide⟩) 140 (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) (⟨29398593,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11795_valid endpointValue11796_valid endpointPass11795_10
theorem atomReplay11795 : Numerics.SpanFeatureBounds (atomOwner ⟨11795,by decide⟩) (atomSpan ⟨11795,by decide⟩) (atomLeft ⟨11795,by decide⟩) (atomRight ⟨11795,by decide⟩) := by
  have hs : atomSpan ⟨11795,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11795,by decide⟩ = (⟨31750129423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11795,by decide⟩ = (⟨29398593,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11795_0_0j0
  · exact n11795_0_0j1
  · exact n11795_0_0j2
  · exact n11795_0_0j3
  · exact n11795_0_0j4
  · exact n11795_0_0j5
  · exact n11795_0_0j6
  · exact n11795_0_0j7
  · exact n11795_0_0j8
  · exact n11795_0_0j9
  · exact n11795_0_0j10
private theorem n11796_0_0j0 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t0
private theorem n11796_0_0j1 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t1
private theorem n11796_0_0j2 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t2
private theorem n11796_0_0j3 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t3
private theorem n11796_0_0j5 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t5
private theorem n11796_0_0j6 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11796_0_0v (fun _ => activeSpan140) n11796_0_0t6
private theorem n11796_0_0j7 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t7
private theorem n11796_0_0j8 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t8
private theorem n11796_0_0j9 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11796_0_0v (by simp) n11796_0_0t9
private theorem n11796_0_0j4 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11796_valid endpointValue11797_valid endpointPass11796_4
private theorem n11796_0_0j10 : SpanFeatureComponent (atomOwner ⟨11796,by decide⟩) 140 (⟨29398593,41943040,by decide,by decide⟩ : ℚ) (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11796_valid endpointValue11797_valid endpointPass11796_10
theorem atomReplay11796 : Numerics.SpanFeatureBounds (atomOwner ⟨11796,by decide⟩) (atomSpan ⟨11796,by decide⟩) (atomLeft ⟨11796,by decide⟩) (atomRight ⟨11796,by decide⟩) := by
  have hs : atomSpan ⟨11796,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11796,by decide⟩ = (⟨29398593,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11796,by decide⟩ = (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11796_0_0j0
  · exact n11796_0_0j1
  · exact n11796_0_0j2
  · exact n11796_0_0j3
  · exact n11796_0_0j4
  · exact n11796_0_0j5
  · exact n11796_0_0j6
  · exact n11796_0_0j7
  · exact n11796_0_0j8
  · exact n11796_0_0j9
  · exact n11796_0_0j10
private theorem n11797_0_0j0 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t0
private theorem n11797_0_0j1 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t1
private theorem n11797_0_0j2 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t2
private theorem n11797_0_0j3 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t3
private theorem n11797_0_0j5 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t5
private theorem n11797_0_0j6 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11797_0_0v (fun _ => activeSpan140) n11797_0_0t6
private theorem n11797_0_0j7 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t7
private theorem n11797_0_0j8 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t8
private theorem n11797_0_0j9 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11797_0_0v (by simp) n11797_0_0t9
private theorem n11797_0_0j4 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11797_valid endpointValue11798_valid endpointPass11797_4
private theorem n11797_0_0j10 : SpanFeatureComponent (atomOwner ⟨11797,by decide⟩) 140 (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) (⟨19844491,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11797_valid endpointValue11798_valid endpointPass11797_10
theorem atomReplay11797 : Numerics.SpanFeatureBounds (atomOwner ⟨11797,by decide⟩) (atomSpan ⟨11797,by decide⟩) (atomLeft ⟨11797,by decide⟩) (atomRight ⟨11797,by decide⟩) := by
  have hs : atomSpan ⟨11797,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11797,by decide⟩ = (⟨31750832501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11797,by decide⟩ = (⟨19844491,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11797_0_0j0
  · exact n11797_0_0j1
  · exact n11797_0_0j2
  · exact n11797_0_0j3
  · exact n11797_0_0j4
  · exact n11797_0_0j5
  · exact n11797_0_0j6
  · exact n11797_0_0j7
  · exact n11797_0_0j8
  · exact n11797_0_0j9
  · exact n11797_0_0j10
private theorem n11798_0_0j0 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t0
private theorem n11798_0_0j1 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t1
private theorem n11798_0_0j2 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t2
private theorem n11798_0_0j3 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t3
private theorem n11798_0_0j5 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t5
private theorem n11798_0_0j6 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11798_0_0v (fun _ => activeSpan140) n11798_0_0t6
private theorem n11798_0_0j7 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t7
private theorem n11798_0_0j8 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t8
private theorem n11798_0_0j9 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11798_0_0v (by simp) n11798_0_0t9
private theorem n11798_0_0j4 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11798_valid endpointValue11799_valid endpointPass11798_4
private theorem n11798_0_0j10 : SpanFeatureComponent (atomOwner ⟨11798,by decide⟩) 140 (⟨19844491,28311552,by decide,by decide⟩ : ℚ) (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11798_valid endpointValue11799_valid endpointPass11798_10
theorem atomReplay11798 : Numerics.SpanFeatureBounds (atomOwner ⟨11798,by decide⟩) (atomSpan ⟨11798,by decide⟩) (atomLeft ⟨11798,by decide⟩) (atomRight ⟨11798,by decide⟩) := by
  have hs : atomSpan ⟨11798,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11798,by decide⟩ = (⟨19844491,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11798,by decide⟩ = (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11798_0_0j0
  · exact n11798_0_0j1
  · exact n11798_0_0j2
  · exact n11798_0_0j3
  · exact n11798_0_0j4
  · exact n11798_0_0j5
  · exact n11798_0_0j6
  · exact n11798_0_0j7
  · exact n11798_0_0j8
  · exact n11798_0_0j9
  · exact n11798_0_0j10
private theorem n11799_0_0j0 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t0
private theorem n11799_0_0j1 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t1
private theorem n11799_0_0j2 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t2
private theorem n11799_0_0j3 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t3
private theorem n11799_0_0j5 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t5
private theorem n11799_0_0j6 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11799_0_0v (fun _ => activeSpan140) n11799_0_0t6
private theorem n11799_0_0j7 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t7
private theorem n11799_0_0j8 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t8
private theorem n11799_0_0j9 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11799_0_0v (by simp) n11799_0_0t9
private theorem n11799_0_0j4 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11799_valid endpointValue11800_valid endpointPass11799_4
private theorem n11799_0_0j10 : SpanFeatureComponent (atomOwner ⟨11799,by decide⟩) 140 (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11799_valid endpointValue11800_valid endpointPass11799_10
theorem atomReplay11799 : Numerics.SpanFeatureBounds (atomOwner ⟨11799,by decide⟩) (atomSpan ⟨11799,by decide⟩) (atomLeft ⟨11799,by decide⟩) (atomRight ⟨11799,by decide⟩) := by
  have hs : atomSpan ⟨11799,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11799,by decide⟩ = (⟨1175982953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11799,by decide⟩ = (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11799_0_0j0
  · exact n11799_0_0j1
  · exact n11799_0_0j2
  · exact n11799_0_0j3
  · exact n11799_0_0j4
  · exact n11799_0_0j5
  · exact n11799_0_0j6
  · exact n11799_0_0j7
  · exact n11799_0_0j8
  · exact n11799_0_0j9
  · exact n11799_0_0j10
private theorem n11800_0_0j0 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t0
private theorem n11800_0_0j1 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t1
private theorem n11800_0_0j2 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t2
private theorem n11800_0_0j3 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t3
private theorem n11800_0_0j5 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t5
private theorem n11800_0_0j6 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11800_0_0v (fun _ => activeSpan140) n11800_0_0t6
private theorem n11800_0_0j7 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t7
private theorem n11800_0_0j8 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t8
private theorem n11800_0_0j9 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11800_0_0v (by simp) n11800_0_0t9
private theorem n11800_0_0j4 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11800_valid endpointValue11801_valid endpointPass11800_4
private theorem n11800_0_0j10 : SpanFeatureComponent (atomOwner ⟨11800,by decide⟩) 140 (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11800_valid endpointValue11801_valid endpointPass11800_10
theorem atomReplay11800 : Numerics.SpanFeatureBounds (atomOwner ⟨11800,by decide⟩) (atomSpan ⟨11800,by decide⟩) (atomLeft ⟨11800,by decide⟩) (atomRight ⟨11800,by decide⟩) := by
  have hs : atomSpan ⟨11800,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11800,by decide⟩ = (⟨3968986861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11800,by decide⟩ = (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11800_0_0j0
  · exact n11800_0_0j1
  · exact n11800_0_0j2
  · exact n11800_0_0j3
  · exact n11800_0_0j4
  · exact n11800_0_0j5
  · exact n11800_0_0j6
  · exact n11800_0_0j7
  · exact n11800_0_0j8
  · exact n11800_0_0j9
  · exact n11800_0_0j10
private theorem n11801_0_0j0 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t0
private theorem n11801_0_0j1 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t1
private theorem n11801_0_0j2 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t2
private theorem n11801_0_0j3 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t3
private theorem n11801_0_0j5 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t5
private theorem n11801_0_0j6 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11801_0_0v (fun _ => activeSpan140) n11801_0_0t6
private theorem n11801_0_0j7 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t7
private theorem n11801_0_0j8 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t8
private theorem n11801_0_0j9 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11801_0_0v (by simp) n11801_0_0t9
private theorem n11801_0_0j4 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11801_valid endpointValue11802_valid endpointPass11801_4
private theorem n11801_0_0j10 : SpanFeatureComponent (atomOwner ⟨11801,by decide⟩) 140 (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) (⟨2296919,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11801_valid endpointValue11802_valid endpointPass11801_10
theorem atomReplay11801 : Numerics.SpanFeatureBounds (atomOwner ⟨11801,by decide⟩) (atomSpan ⟨11801,by decide⟩) (atomLeft ⟨11801,by decide⟩) (atomRight ⟨11801,by decide⟩) := by
  have hs : atomSpan ⟨11801,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11801,by decide⟩ = (⟨6350450213,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11801,by decide⟩ = (⟨2296919,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11801_0_0j0
  · exact n11801_0_0j1
  · exact n11801_0_0j2
  · exact n11801_0_0j3
  · exact n11801_0_0j4
  · exact n11801_0_0j5
  · exact n11801_0_0j6
  · exact n11801_0_0j7
  · exact n11801_0_0j8
  · exact n11801_0_0j9
  · exact n11801_0_0j10
private theorem n11802_0_0j0 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t0
private theorem n11802_0_0j1 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t1
private theorem n11802_0_0j2 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t2
private theorem n11802_0_0j3 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t3
private theorem n11802_0_0j5 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t5
private theorem n11802_0_0j6 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11802_0_0v (fun _ => activeSpan140) n11802_0_0t6
private theorem n11802_0_0j7 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t7
private theorem n11802_0_0j8 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t8
private theorem n11802_0_0j9 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11802_0_0v (by simp) n11802_0_0t9
private theorem n11802_0_0j4 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11802_valid endpointValue11803_valid endpointPass11802_4
private theorem n11802_0_0j10 : SpanFeatureComponent (atomOwner ⟨11802,by decide⟩) 140 (⟨2296919,3276800,by decide,by decide⟩ : ℚ) (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11802_valid endpointValue11803_valid endpointPass11802_10
theorem atomReplay11802 : Numerics.SpanFeatureBounds (atomOwner ⟨11802,by decide⟩) (atomSpan ⟨11802,by decide⟩) (atomLeft ⟨11802,by decide⟩) (atomRight ⟨11802,by decide⟩) := by
  have hs : atomSpan ⟨11802,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11802,by decide⟩ = (⟨2296919,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11802,by decide⟩ = (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11802_0_0j0
  · exact n11802_0_0j1
  · exact n11802_0_0j2
  · exact n11802_0_0j3
  · exact n11802_0_0j4
  · exact n11802_0_0j5
  · exact n11802_0_0j6
  · exact n11802_0_0j7
  · exact n11802_0_0j8
  · exact n11802_0_0j9
  · exact n11802_0_0j10
private theorem n11803_0_0j0 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t0
private theorem n11803_0_0j1 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t1
private theorem n11803_0_0j2 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t2
private theorem n11803_0_0j3 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t3
private theorem n11803_0_0j5 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t5
private theorem n11803_0_0j6 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11803_0_0v (fun _ => activeSpan140) n11803_0_0t6
private theorem n11803_0_0j7 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t7
private theorem n11803_0_0j8 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t8
private theorem n11803_0_0j9 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11803_0_0v (by simp) n11803_0_0t9
private theorem n11803_0_0j4 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11803_valid endpointValue11804_valid endpointPass11803_4
private theorem n11803_0_0j10 : SpanFeatureComponent (atomOwner ⟨11803,by decide⟩) 140 (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11803_valid endpointValue11804_valid endpointPass11803_10
theorem atomReplay11803 : Numerics.SpanFeatureBounds (atomOwner ⟨11803,by decide⟩) (atomSpan ⟨11803,by decide⟩) (atomLeft ⟨11803,by decide⟩) (atomRight ⟨11803,by decide⟩) := by
  have hs : atomSpan ⟨11803,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11803,by decide⟩ = (⟨6350593291,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11803,by decide⟩ = (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11803_0_0j0
  · exact n11803_0_0j1
  · exact n11803_0_0j2
  · exact n11803_0_0j3
  · exact n11803_0_0j4
  · exact n11803_0_0j5
  · exact n11803_0_0j6
  · exact n11803_0_0j7
  · exact n11803_0_0j8
  · exact n11803_0_0j9
  · exact n11803_0_0j10
private theorem n11804_0_0j0 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t0
private theorem n11804_0_0j1 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t1
private theorem n11804_0_0j2 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t2
private theorem n11804_0_0j3 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t3
private theorem n11804_0_0j5 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t5
private theorem n11804_0_0j6 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11804_0_0v (fun _ => activeSpan140) n11804_0_0t6
private theorem n11804_0_0j7 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t7
private theorem n11804_0_0j8 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t8
private theorem n11804_0_0j9 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11804_0_0v (by simp) n11804_0_0t9
private theorem n11804_0_0j4 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11804_valid endpointValue11805_valid endpointPass11804_4
private theorem n11804_0_0j10 : SpanFeatureComponent (atomOwner ⟨11804,by decide⟩) 140 (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11804_valid endpointValue11805_valid endpointPass11804_10
theorem atomReplay11804 : Numerics.SpanFeatureBounds (atomOwner ⟨11804,by decide⟩) (atomSpan ⟨11804,by decide⟩) (atomLeft ⟨11804,by decide⟩) (atomRight ⟨11804,by decide⟩) := by
  have hs : atomSpan ⟨11804,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11804,by decide⟩ = (⟨3969165707,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11804,by decide⟩ = (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11804_0_0j0
  · exact n11804_0_0j1
  · exact n11804_0_0j2
  · exact n11804_0_0j3
  · exact n11804_0_0j4
  · exact n11804_0_0j5
  · exact n11804_0_0j6
  · exact n11804_0_0j7
  · exact n11804_0_0j8
  · exact n11804_0_0j9
  · exact n11804_0_0j10
private theorem n11805_0_0j0 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t0
private theorem n11805_0_0j1 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t1
private theorem n11805_0_0j2 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t2
private theorem n11805_0_0j3 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t3
private theorem n11805_0_0j5 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t5
private theorem n11805_0_0j6 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11805_0_0v (fun _ => activeSpan140) n11805_0_0t6
private theorem n11805_0_0j7 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t7
private theorem n11805_0_0j8 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t8
private theorem n11805_0_0j9 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11805_0_0v (by simp) n11805_0_0t9
private theorem n11805_0_0j4 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11805_valid endpointValue11806_valid endpointPass11805_4
private theorem n11805_0_0j10 : SpanFeatureComponent (atomOwner ⟨11805,by decide⟩) 140 (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) (⟨99231397,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11805_valid endpointValue11806_valid endpointPass11805_10
theorem atomReplay11805 : Numerics.SpanFeatureBounds (atomOwner ⟨11805,by decide⟩) (atomSpan ⟨11805,by decide⟩) (atomLeft ⟨11805,by decide⟩) (atomRight ⟨11805,by decide⟩) := by
  have hs : atomSpan ⟨11805,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11805,by decide⟩ = (⟨1176062439,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11805,by decide⟩ = (⟨99231397,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11805_0_0j0
  · exact n11805_0_0j1
  · exact n11805_0_0j2
  · exact n11805_0_0j3
  · exact n11805_0_0j4
  · exact n11805_0_0j5
  · exact n11805_0_0j6
  · exact n11805_0_0j7
  · exact n11805_0_0j8
  · exact n11805_0_0j9
  · exact n11805_0_0j10
private theorem n11806_0_0j0 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t0
private theorem n11806_0_0j1 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t1
private theorem n11806_0_0j2 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t2
private theorem n11806_0_0j3 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t3
private theorem n11806_0_0j5 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t5
private theorem n11806_0_0j6 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11806_0_0v (fun _ => activeSpan140) n11806_0_0t6
private theorem n11806_0_0j7 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t7
private theorem n11806_0_0j8 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t8
private theorem n11806_0_0j9 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11806_0_0v (by simp) n11806_0_0t9
private theorem n11806_0_0j4 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11806_valid endpointValue11807_valid endpointPass11806_4
private theorem n11806_0_0j10 : SpanFeatureComponent (atomOwner ⟨11806,by decide⟩) 140 (⟨99231397,141557760,by decide,by decide⟩ : ℚ) (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11806_valid endpointValue11807_valid endpointPass11806_10
theorem atomReplay11806 : Numerics.SpanFeatureBounds (atomOwner ⟨11806,by decide⟩) (atomSpan ⟨11806,by decide⟩) (atomLeft ⟨11806,by decide⟩) (atomRight ⟨11806,by decide⟩) := by
  have hs : atomSpan ⟨11806,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11806,by decide⟩ = (⟨99231397,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11806,by decide⟩ = (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11806_0_0j0
  · exact n11806_0_0j1
  · exact n11806_0_0j2
  · exact n11806_0_0j3
  · exact n11806_0_0j4
  · exact n11806_0_0j5
  · exact n11806_0_0j6
  · exact n11806_0_0j7
  · exact n11806_0_0j8
  · exact n11806_0_0j9
  · exact n11806_0_0j10
private theorem n11807_0_0j0 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t0
private theorem n11807_0_0j1 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t1
private theorem n11807_0_0j2 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t2
private theorem n11807_0_0j3 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t3
private theorem n11807_0_0j5 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t5
private theorem n11807_0_0j6 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11807_0_0v (fun _ => activeSpan140) n11807_0_0t6
private theorem n11807_0_0j7 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t7
private theorem n11807_0_0j8 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t8
private theorem n11807_0_0j9 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11807_0_0v (by simp) n11807_0_0t9
private theorem n11807_0_0j4 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11807_valid endpointValue11808_valid endpointPass11807_4
private theorem n11807_0_0j10 : SpanFeatureComponent (atomOwner ⟨11807,by decide⟩) 140 (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) (⟨29402567,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11807_valid endpointValue11808_valid endpointPass11807_10
theorem atomReplay11807 : Numerics.SpanFeatureBounds (atomOwner ⟨11807,by decide⟩) (atomSpan ⟨11807,by decide⟩) (atomLeft ⟨11807,by decide⟩) (atomRight ⟨11807,by decide⟩) := by
  have hs : atomSpan ⟨11807,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11807,by decide⟩ = (⟨31754409211,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11807,by decide⟩ = (⟨29402567,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11807_0_0j0
  · exact n11807_0_0j1
  · exact n11807_0_0j2
  · exact n11807_0_0j3
  · exact n11807_0_0j4
  · exact n11807_0_0j5
  · exact n11807_0_0j6
  · exact n11807_0_0j7
  · exact n11807_0_0j8
  · exact n11807_0_0j9
  · exact n11807_0_0j10

theorem replayPart368 : CoversIndices AtomReplayed 11776 11808 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11776 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11776
  · intro h
    exact atomReplay11777
  · intro h
    exact atomReplay11778
  · intro h
    exact atomReplay11779
  · intro h
    exact atomReplay11780
  · intro h
    exact atomReplay11781
  · intro h
    exact atomReplay11782
  · intro h
    exact atomReplay11783
  · intro h
    exact atomReplay11784
  · intro h
    exact atomReplay11785
  · intro h
    exact atomReplay11786
  · intro h
    exact atomReplay11787
  · intro h
    exact atomReplay11788
  · intro h
    exact atomReplay11789
  · intro h
    exact atomReplay11790
  · intro h
    exact atomReplay11791
  · intro h
    exact atomReplay11792
  · intro h
    exact atomReplay11793
  · intro h
    exact atomReplay11794
  · intro h
    exact atomReplay11795
  · intro h
    exact atomReplay11796
  · intro h
    exact atomReplay11797
  · intro h
    exact atomReplay11798
  · intro h
    exact atomReplay11799
  · intro h
    exact atomReplay11800
  · intro h
    exact atomReplay11801
  · intro h
    exact atomReplay11802
  · intro h
    exact atomReplay11803
  · intro h
    exact atomReplay11804
  · intro h
    exact atomReplay11805
  · intro h
    exact atomReplay11806
  · intro h
    exact atomReplay11807
end Frankl.CertificateFeature
