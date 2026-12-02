import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part397
import Frankl.CertificateFeatureReplay.Part395
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12704_0_0j0 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t0
private theorem n12704_0_0j1 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t1
private theorem n12704_0_0j2 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t2
private theorem n12704_0_0j3 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t3
private theorem n12704_0_0j5 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t5
private theorem n12704_0_0j6 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12704_0_0v (fun _ => activeSpan143) n12704_0_0t6
private theorem n12704_0_0j7 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t7
private theorem n12704_0_0j8 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t8
private theorem n12704_0_0j9 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12704_0_0v (by simp) n12704_0_0t9
private theorem n12704_0_0j4 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12704_valid endpointValue12705_valid endpointPass12704_4
private theorem n12704_0_0j10 : SpanFeatureComponent (atomOwner ⟨12704,by decide⟩) 143 (⟨507214727,707788800,by decide,by decide⟩ : ℚ) (⟨63405107,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12704_valid endpointValue12705_valid endpointPass12704_10
theorem atomReplay12704 : Numerics.SpanFeatureBounds (atomOwner ⟨12704,by decide⟩) (atomSpan ⟨12704,by decide⟩) (atomLeft ⟨12704,by decide⟩) (atomRight ⟨12704,by decide⟩) := by
  have hs : atomSpan ⟨12704,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12704,by decide⟩ = (⟨507214727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12704,by decide⟩ = (⟨63405107,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12704_0_0j0
  · exact n12704_0_0j1
  · exact n12704_0_0j2
  · exact n12704_0_0j3
  · exact n12704_0_0j4
  · exact n12704_0_0j5
  · exact n12704_0_0j6
  · exact n12704_0_0j7
  · exact n12704_0_0j8
  · exact n12704_0_0j9
  · exact n12704_0_0j10
private theorem n12705_0_0j0 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t0
private theorem n12705_0_0j1 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t1
private theorem n12705_0_0j2 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t2
private theorem n12705_0_0j3 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t3
private theorem n12705_0_0j5 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t5
private theorem n12705_0_0j6 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12705_0_0v (fun _ => activeSpan143) n12705_0_0t6
private theorem n12705_0_0j7 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t7
private theorem n12705_0_0j8 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t8
private theorem n12705_0_0j9 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12705_0_0v (by simp) n12705_0_0t9
private theorem n12705_0_0j4 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12705_valid endpointValue12706_valid endpointPass12705_4
private theorem n12705_0_0j10 : SpanFeatureComponent (atomOwner ⟨12705,by decide⟩) 143 (⟨63405107,88473600,by decide,by decide⟩ : ℚ) (⟨18787671,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12705_valid endpointValue12706_valid endpointPass12705_10
theorem atomReplay12705 : Numerics.SpanFeatureBounds (atomOwner ⟨12705,by decide⟩) (atomSpan ⟨12705,by decide⟩) (atomLeft ⟨12705,by decide⟩) (atomRight ⟨12705,by decide⟩) := by
  have hs : atomSpan ⟨12705,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12705,by decide⟩ = (⟨63405107,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12705,by decide⟩ = (⟨18787671,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12705_0_0j0
  · exact n12705_0_0j1
  · exact n12705_0_0j2
  · exact n12705_0_0j3
  · exact n12705_0_0j4
  · exact n12705_0_0j5
  · exact n12705_0_0j6
  · exact n12705_0_0j7
  · exact n12705_0_0j8
  · exact n12705_0_0j9
  · exact n12705_0_0j10
private theorem n12706_0_0j0 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t0
private theorem n12706_0_0j1 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t1
private theorem n12706_0_0j2 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t2
private theorem n12706_0_0j3 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t3
private theorem n12706_0_0j5 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t5
private theorem n12706_0_0j6 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12706_0_0v (fun _ => activeSpan143) n12706_0_0t6
private theorem n12706_0_0j7 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t7
private theorem n12706_0_0j8 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t8
private theorem n12706_0_0j9 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12706_0_0v (by simp) n12706_0_0t9
private theorem n12706_0_0j4 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12706_valid endpointValue12707_valid endpointPass12706_4
private theorem n12706_0_0j10 : SpanFeatureComponent (atomOwner ⟨12706,by decide⟩) 143 (⟨18787671,26214400,by decide,by decide⟩ : ℚ) (⟨7926461,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12706_valid endpointValue12707_valid endpointPass12706_10
theorem atomReplay12706 : Numerics.SpanFeatureBounds (atomOwner ⟨12706,by decide⟩) (atomSpan ⟨12706,by decide⟩) (atomLeft ⟨12706,by decide⟩) (atomRight ⟨12706,by decide⟩) := by
  have hs : atomSpan ⟨12706,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12706,by decide⟩ = (⟨18787671,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12706,by decide⟩ = (⟨7926461,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12706_0_0j0
  · exact n12706_0_0j1
  · exact n12706_0_0j2
  · exact n12706_0_0j3
  · exact n12706_0_0j4
  · exact n12706_0_0j5
  · exact n12706_0_0j6
  · exact n12706_0_0j7
  · exact n12706_0_0j8
  · exact n12706_0_0j9
  · exact n12706_0_0j10
private theorem n12707_0_0j0 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t0
private theorem n12707_0_0j1 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t1
private theorem n12707_0_0j2 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t2
private theorem n12707_0_0j3 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t3
private theorem n12707_0_0j5 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t5
private theorem n12707_0_0j6 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12707_0_0v (fun _ => activeSpan143) n12707_0_0t6
private theorem n12707_0_0j7 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t7
private theorem n12707_0_0j8 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t8
private theorem n12707_0_0j9 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12707_0_0v (by simp) n12707_0_0t9
private theorem n12707_0_0j4 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12707_valid endpointValue12708_valid endpointPass12707_4
private theorem n12707_0_0j10 : SpanFeatureComponent (atomOwner ⟨12707,by decide⟩) 143 (⟨7926461,11059200,by decide,by decide⟩ : ℚ) (⟨507320011,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12707_valid endpointValue12708_valid endpointPass12707_10
theorem atomReplay12707 : Numerics.SpanFeatureBounds (atomOwner ⟨12707,by decide⟩) (atomSpan ⟨12707,by decide⟩) (atomLeft ⟨12707,by decide⟩) (atomRight ⟨12707,by decide⟩) := by
  have hs : atomSpan ⟨12707,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12707,by decide⟩ = (⟨7926461,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12707,by decide⟩ = (⟨507320011,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12707_0_0j0
  · exact n12707_0_0j1
  · exact n12707_0_0j2
  · exact n12707_0_0j3
  · exact n12707_0_0j4
  · exact n12707_0_0j5
  · exact n12707_0_0j6
  · exact n12707_0_0j7
  · exact n12707_0_0j8
  · exact n12707_0_0j9
  · exact n12707_0_0j10
private theorem n12708_0_0j0 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t0
private theorem n12708_0_0j1 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t1
private theorem n12708_0_0j2 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t2
private theorem n12708_0_0j3 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t3
private theorem n12708_0_0j5 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t5
private theorem n12708_0_0j6 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12708_0_0v (fun _ => activeSpan143) n12708_0_0t6
private theorem n12708_0_0j7 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t7
private theorem n12708_0_0j8 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t8
private theorem n12708_0_0j9 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12708_0_0v (by simp) n12708_0_0t9
private theorem n12708_0_0j4 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12708_valid endpointValue12709_valid endpointPass12708_4
private theorem n12708_0_0j10 : SpanFeatureComponent (atomOwner ⟨12708,by decide⟩) 143 (⟨507320011,707788800,by decide,by decide⟩ : ℚ) (⟨2348827,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12708_valid endpointValue12709_valid endpointPass12708_10
theorem atomReplay12708 : Numerics.SpanFeatureBounds (atomOwner ⟨12708,by decide⟩) (atomSpan ⟨12708,by decide⟩) (atomLeft ⟨12708,by decide⟩) (atomRight ⟨12708,by decide⟩) := by
  have hs : atomSpan ⟨12708,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12708,by decide⟩ = (⟨507320011,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12708,by decide⟩ = (⟨2348827,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12708_0_0j0
  · exact n12708_0_0j1
  · exact n12708_0_0j2
  · exact n12708_0_0j3
  · exact n12708_0_0j4
  · exact n12708_0_0j5
  · exact n12708_0_0j6
  · exact n12708_0_0j7
  · exact n12708_0_0j8
  · exact n12708_0_0j9
  · exact n12708_0_0j10
private theorem n12709_0_0j0 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t0
private theorem n12709_0_0j1 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t1
private theorem n12709_0_0j2 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t2
private theorem n12709_0_0j3 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t3
private theorem n12709_0_0j5 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t5
private theorem n12709_0_0j6 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12709_0_0v (fun _ => activeSpan143) n12709_0_0t6
private theorem n12709_0_0j7 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t7
private theorem n12709_0_0j8 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t8
private theorem n12709_0_0j9 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12709_0_0v (by simp) n12709_0_0t9
private theorem n12709_0_0j4 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12709_valid endpointValue12710_valid endpointPass12709_4
private theorem n12709_0_0j10 : SpanFeatureComponent (atomOwner ⟨12709,by decide⟩) 143 (⟨2348827,3276800,by decide,by decide⟩ : ℚ) (⟨507373361,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12709_valid endpointValue12710_valid endpointPass12709_10
theorem atomReplay12709 : Numerics.SpanFeatureBounds (atomOwner ⟨12709,by decide⟩) (atomSpan ⟨12709,by decide⟩) (atomLeft ⟨12709,by decide⟩) (atomRight ⟨12709,by decide⟩) := by
  have hs : atomSpan ⟨12709,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12709,by decide⟩ = (⟨2348827,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12709,by decide⟩ = (⟨507373361,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12709_0_0j0
  · exact n12709_0_0j1
  · exact n12709_0_0j2
  · exact n12709_0_0j3
  · exact n12709_0_0j4
  · exact n12709_0_0j5
  · exact n12709_0_0j6
  · exact n12709_0_0j7
  · exact n12709_0_0j8
  · exact n12709_0_0j9
  · exact n12709_0_0j10
private theorem n12710_0_0j0 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t0
private theorem n12710_0_0j1 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t1
private theorem n12710_0_0j2 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t2
private theorem n12710_0_0j3 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t3
private theorem n12710_0_0j5 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t5
private theorem n12710_0_0j6 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12710_0_0v (fun _ => activeSpan143) n12710_0_0t6
private theorem n12710_0_0j7 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t7
private theorem n12710_0_0j8 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t8
private theorem n12710_0_0j9 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12710_0_0v (by simp) n12710_0_0t9
private theorem n12710_0_0j4 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12710_valid endpointValue12711_valid endpointPass12710_4
private theorem n12710_0_0j10 : SpanFeatureComponent (atomOwner ⟨12710,by decide⟩) 143 (⟨507373361,707788800,by decide,by decide⟩ : ℚ) (⟨123877,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12710_valid endpointValue12711_valid endpointPass12710_10
theorem atomReplay12710 : Numerics.SpanFeatureBounds (atomOwner ⟨12710,by decide⟩) (atomSpan ⟨12710,by decide⟩) (atomLeft ⟨12710,by decide⟩) (atomRight ⟨12710,by decide⟩) := by
  have hs : atomSpan ⟨12710,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12710,by decide⟩ = (⟨507373361,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12710,by decide⟩ = (⟨123877,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12710_0_0j0
  · exact n12710_0_0j1
  · exact n12710_0_0j2
  · exact n12710_0_0j3
  · exact n12710_0_0j4
  · exact n12710_0_0j5
  · exact n12710_0_0j6
  · exact n12710_0_0j7
  · exact n12710_0_0j8
  · exact n12710_0_0j9
  · exact n12710_0_0j10
private theorem n12711_0_0j0 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t0
private theorem n12711_0_0j1 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t1
private theorem n12711_0_0j2 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t2
private theorem n12711_0_0j3 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t3
private theorem n12711_0_0j5 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t5
private theorem n12711_0_0j6 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12711_0_0v (fun _ => activeSpan143) n12711_0_0t6
private theorem n12711_0_0j7 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t7
private theorem n12711_0_0j8 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t8
private theorem n12711_0_0j9 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12711_0_0v (by simp) n12711_0_0t9
private theorem n12711_0_0j4 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12711_valid endpointValue12712_valid endpointPass12711_4
private theorem n12711_0_0j10 : SpanFeatureComponent (atomOwner ⟨12711,by decide⟩) 143 (⟨123877,172800,by decide,by decide⟩ : ℚ) (⟨18793597,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12711_valid endpointValue12712_valid endpointPass12711_10
theorem atomReplay12711 : Numerics.SpanFeatureBounds (atomOwner ⟨12711,by decide⟩) (atomSpan ⟨12711,by decide⟩) (atomLeft ⟨12711,by decide⟩) (atomRight ⟨12711,by decide⟩) := by
  have hs : atomSpan ⟨12711,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12711,by decide⟩ = (⟨123877,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12711,by decide⟩ = (⟨18793597,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12711_0_0j0
  · exact n12711_0_0j1
  · exact n12711_0_0j2
  · exact n12711_0_0j3
  · exact n12711_0_0j4
  · exact n12711_0_0j5
  · exact n12711_0_0j6
  · exact n12711_0_0j7
  · exact n12711_0_0j8
  · exact n12711_0_0j9
  · exact n12711_0_0j10
private theorem n12712_0_0j0 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t0
private theorem n12712_0_0j1 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t1
private theorem n12712_0_0j2 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t2
private theorem n12712_0_0j3 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t3
private theorem n12712_0_0j5 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t5
private theorem n12712_0_0j6 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12712_0_0v (fun _ => activeSpan143) n12712_0_0t6
private theorem n12712_0_0j7 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t7
private theorem n12712_0_0j8 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t8
private theorem n12712_0_0j9 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12712_0_0v (by simp) n12712_0_0t9
private theorem n12712_0_0j4 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12712_valid endpointValue12713_valid endpointPass12712_4
private theorem n12712_0_0j10 : SpanFeatureComponent (atomOwner ⟨12712,by decide⟩) 143 (⟨18793597,26214400,by decide,by decide⟩ : ℚ) (⟨63431767,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12712_valid endpointValue12713_valid endpointPass12712_10
theorem atomReplay12712 : Numerics.SpanFeatureBounds (atomOwner ⟨12712,by decide⟩) (atomSpan ⟨12712,by decide⟩) (atomLeft ⟨12712,by decide⟩) (atomRight ⟨12712,by decide⟩) := by
  have hs : atomSpan ⟨12712,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12712,by decide⟩ = (⟨18793597,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12712,by decide⟩ = (⟨63431767,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12712_0_0j0
  · exact n12712_0_0j1
  · exact n12712_0_0j2
  · exact n12712_0_0j3
  · exact n12712_0_0j4
  · exact n12712_0_0j5
  · exact n12712_0_0j6
  · exact n12712_0_0j7
  · exact n12712_0_0j8
  · exact n12712_0_0j9
  · exact n12712_0_0j10
private theorem n12713_0_0j0 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t0
private theorem n12713_0_0j1 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t1
private theorem n12713_0_0j2 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t2
private theorem n12713_0_0j3 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t3
private theorem n12713_0_0j5 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t5
private theorem n12713_0_0j6 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12713_0_0v (fun _ => activeSpan143) n12713_0_0t6
private theorem n12713_0_0j7 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t7
private theorem n12713_0_0j8 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t8
private theorem n12713_0_0j9 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12713_0_0v (by simp) n12713_0_0t9
private theorem n12713_0_0j4 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12713_valid endpointValue12714_valid endpointPass12713_4
private theorem n12713_0_0j10 : SpanFeatureComponent (atomOwner ⟨12713,by decide⟩) 143 (⟨63431767,88473600,by decide,by decide⟩ : ℚ) (⟨507481237,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12713_valid endpointValue12714_valid endpointPass12713_10
theorem atomReplay12713 : Numerics.SpanFeatureBounds (atomOwner ⟨12713,by decide⟩) (atomSpan ⟨12713,by decide⟩) (atomLeft ⟨12713,by decide⟩) (atomRight ⟨12713,by decide⟩) := by
  have hs : atomSpan ⟨12713,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12713,by decide⟩ = (⟨63431767,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12713,by decide⟩ = (⟨507481237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12713_0_0j0
  · exact n12713_0_0j1
  · exact n12713_0_0j2
  · exact n12713_0_0j3
  · exact n12713_0_0j4
  · exact n12713_0_0j5
  · exact n12713_0_0j6
  · exact n12713_0_0j7
  · exact n12713_0_0j8
  · exact n12713_0_0j9
  · exact n12713_0_0j10
private theorem n12714_0_0j0 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t0
private theorem n12714_0_0j1 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t1
private theorem n12714_0_0j2 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t2
private theorem n12714_0_0j3 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t3
private theorem n12714_0_0j5 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t5
private theorem n12714_0_0j6 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12714_0_0v (fun _ => activeSpan143) n12714_0_0t6
private theorem n12714_0_0j7 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t7
private theorem n12714_0_0j8 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t8
private theorem n12714_0_0j9 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12714_0_0v (by simp) n12714_0_0t9
private theorem n12714_0_0j4 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12714_valid endpointValue12715_valid endpointPass12714_4
private theorem n12714_0_0j10 : SpanFeatureComponent (atomOwner ⟨12714,by decide⟩) 143 (⟨507481237,707788800,by decide,by decide⟩ : ℚ) (⟨293697,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12714_valid endpointValue12715_valid endpointPass12714_10
theorem atomReplay12714 : Numerics.SpanFeatureBounds (atomOwner ⟨12714,by decide⟩) (atomSpan ⟨12714,by decide⟩) (atomLeft ⟨12714,by decide⟩) (atomRight ⟨12714,by decide⟩) := by
  have hs : atomSpan ⟨12714,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12714,by decide⟩ = (⟨507481237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12714,by decide⟩ = (⟨293697,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12714_0_0j0
  · exact n12714_0_0j1
  · exact n12714_0_0j2
  · exact n12714_0_0j3
  · exact n12714_0_0j4
  · exact n12714_0_0j5
  · exact n12714_0_0j6
  · exact n12714_0_0j7
  · exact n12714_0_0j8
  · exact n12714_0_0j9
  · exact n12714_0_0j10
private theorem n12715_0_0j0 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t0
private theorem n12715_0_0j1 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t1
private theorem n12715_0_0j2 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t2
private theorem n12715_0_0j3 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t3
private theorem n12715_0_0j5 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t5
private theorem n12715_0_0j6 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12715_0_0v (fun _ => activeSpan143) n12715_0_0t6
private theorem n12715_0_0j7 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t7
private theorem n12715_0_0j8 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t8
private theorem n12715_0_0j9 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12715_0_0v (by simp) n12715_0_0t9
private theorem n12715_0_0j4 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12715_valid endpointValue12716_valid endpointPass12715_4
private theorem n12715_0_0j10 : SpanFeatureComponent (atomOwner ⟨12715,by decide⟩) 143 (⟨293697,409600,by decide,by decide⟩ : ℚ) (⟨507535667,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12715_valid endpointValue12716_valid endpointPass12715_10
theorem atomReplay12715 : Numerics.SpanFeatureBounds (atomOwner ⟨12715,by decide⟩) (atomSpan ⟨12715,by decide⟩) (atomLeft ⟨12715,by decide⟩) (atomRight ⟨12715,by decide⟩) := by
  have hs : atomSpan ⟨12715,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12715,by decide⟩ = (⟨293697,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12715,by decide⟩ = (⟨507535667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12715_0_0j0
  · exact n12715_0_0j1
  · exact n12715_0_0j2
  · exact n12715_0_0j3
  · exact n12715_0_0j4
  · exact n12715_0_0j5
  · exact n12715_0_0j6
  · exact n12715_0_0j7
  · exact n12715_0_0j8
  · exact n12715_0_0j9
  · exact n12715_0_0j10
private theorem n12716_0_0j0 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t0
private theorem n12716_0_0j1 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t1
private theorem n12716_0_0j2 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t2
private theorem n12716_0_0j3 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t3
private theorem n12716_0_0j5 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t5
private theorem n12716_0_0j6 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12716_0_0v (fun _ => activeSpan143) n12716_0_0t6
private theorem n12716_0_0j7 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t7
private theorem n12716_0_0j8 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t8
private theorem n12716_0_0j9 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12716_0_0v (by simp) n12716_0_0t9
private theorem n12716_0_0j4 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12716_valid endpointValue12717_valid endpointPass12716_4
private theorem n12716_0_0j10 : SpanFeatureComponent (atomOwner ⟨12716,by decide⟩) 143 (⟨507535667,707788800,by decide,by decide⟩ : ℚ) (⟨63445373,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12716_valid endpointValue12717_valid endpointPass12716_10
theorem atomReplay12716 : Numerics.SpanFeatureBounds (atomOwner ⟨12716,by decide⟩) (atomSpan ⟨12716,by decide⟩) (atomLeft ⟨12716,by decide⟩) (atomRight ⟨12716,by decide⟩) := by
  have hs : atomSpan ⟨12716,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12716,by decide⟩ = (⟨507535667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12716,by decide⟩ = (⟨63445373,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12716_0_0j0
  · exact n12716_0_0j1
  · exact n12716_0_0j2
  · exact n12716_0_0j3
  · exact n12716_0_0j4
  · exact n12716_0_0j5
  · exact n12716_0_0j6
  · exact n12716_0_0j7
  · exact n12716_0_0j8
  · exact n12716_0_0j9
  · exact n12716_0_0j10
private theorem n12717_0_0j0 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t0
private theorem n12717_0_0j1 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t1
private theorem n12717_0_0j2 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t2
private theorem n12717_0_0j3 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t3
private theorem n12717_0_0j5 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t5
private theorem n12717_0_0j6 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12717_0_0v (fun _ => activeSpan143) n12717_0_0t6
private theorem n12717_0_0j7 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t7
private theorem n12717_0_0j8 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t8
private theorem n12717_0_0j9 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12717_0_0v (by simp) n12717_0_0t9
private theorem n12717_0_0j4 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12717_valid endpointValue12718_valid endpointPass12717_4
private theorem n12717_0_0j10 : SpanFeatureComponent (atomOwner ⟨12717,by decide⟩) 143 (⟨63445373,88473600,by decide,by decide⟩ : ℚ) (⟨18799643,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12717_valid endpointValue12718_valid endpointPass12717_10
theorem atomReplay12717 : Numerics.SpanFeatureBounds (atomOwner ⟨12717,by decide⟩) (atomSpan ⟨12717,by decide⟩) (atomLeft ⟨12717,by decide⟩) (atomRight ⟨12717,by decide⟩) := by
  have hs : atomSpan ⟨12717,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12717,by decide⟩ = (⟨63445373,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12717,by decide⟩ = (⟨18799643,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12717_0_0j0
  · exact n12717_0_0j1
  · exact n12717_0_0j2
  · exact n12717_0_0j3
  · exact n12717_0_0j4
  · exact n12717_0_0j5
  · exact n12717_0_0j6
  · exact n12717_0_0j7
  · exact n12717_0_0j8
  · exact n12717_0_0j9
  · exact n12717_0_0j10
private theorem n12718_0_0j0 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t0
private theorem n12718_0_0j1 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t1
private theorem n12718_0_0j2 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t2
private theorem n12718_0_0j3 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t3
private theorem n12718_0_0j5 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t5
private theorem n12718_0_0j6 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12718_0_0v (fun _ => activeSpan143) n12718_0_0t6
private theorem n12718_0_0j7 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t7
private theorem n12718_0_0j8 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t8
private theorem n12718_0_0j9 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12718_0_0v (by simp) n12718_0_0t9
private theorem n12718_0_0j4 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12718_valid endpointValue12719_valid endpointPass12718_4
private theorem n12718_0_0j10 : SpanFeatureComponent (atomOwner ⟨12718,by decide⟩) 143 (⟨18799643,26214400,by decide,by decide⟩ : ℚ) (⟨991441,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12718_valid endpointValue12719_valid endpointPass12718_10
theorem atomReplay12718 : Numerics.SpanFeatureBounds (atomOwner ⟨12718,by decide⟩) (atomSpan ⟨12718,by decide⟩) (atomLeft ⟨12718,by decide⟩) (atomRight ⟨12718,by decide⟩) := by
  have hs : atomSpan ⟨12718,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12718,by decide⟩ = (⟨18799643,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12718,by decide⟩ = (⟨991441,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12718_0_0j0
  · exact n12718_0_0j1
  · exact n12718_0_0j2
  · exact n12718_0_0j3
  · exact n12718_0_0j4
  · exact n12718_0_0j5
  · exact n12718_0_0j6
  · exact n12718_0_0j7
  · exact n12718_0_0j8
  · exact n12718_0_0j9
  · exact n12718_0_0j10
private theorem n12719_0_0j0 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t0
private theorem n12719_0_0j1 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t1
private theorem n12719_0_0j2 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t2
private theorem n12719_0_0j3 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t3
private theorem n12719_0_0j5 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t5
private theorem n12719_0_0j6 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12719_0_0v (fun _ => activeSpan143) n12719_0_0t6
private theorem n12719_0_0j7 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t7
private theorem n12719_0_0j8 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t8
private theorem n12719_0_0j9 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12719_0_0v (by simp) n12719_0_0t9
private theorem n12719_0_0j4 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12719_valid endpointValue12720_valid endpointPass12719_4
private theorem n12719_0_0j10 : SpanFeatureComponent (atomOwner ⟨12719,by decide⟩) 143 (⟨991441,1382400,by decide,by decide⟩ : ℚ) (⟨507645271,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12719_valid endpointValue12720_valid endpointPass12719_10
theorem atomReplay12719 : Numerics.SpanFeatureBounds (atomOwner ⟨12719,by decide⟩) (atomSpan ⟨12719,by decide⟩) (atomLeft ⟨12719,by decide⟩) (atomRight ⟨12719,by decide⟩) := by
  have hs : atomSpan ⟨12719,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12719,by decide⟩ = (⟨991441,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12719,by decide⟩ = (⟨507645271,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12719_0_0j0
  · exact n12719_0_0j1
  · exact n12719_0_0j2
  · exact n12719_0_0j3
  · exact n12719_0_0j4
  · exact n12719_0_0j5
  · exact n12719_0_0j6
  · exact n12719_0_0j7
  · exact n12719_0_0j8
  · exact n12719_0_0j9
  · exact n12719_0_0j10
private theorem n12720_0_0j0 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t0
private theorem n12720_0_0j1 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t1
private theorem n12720_0_0j2 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t2
private theorem n12720_0_0j3 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t3
private theorem n12720_0_0j5 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t5
private theorem n12720_0_0j6 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12720_0_0v (fun _ => activeSpan143) n12720_0_0t6
private theorem n12720_0_0j7 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t7
private theorem n12720_0_0j8 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t8
private theorem n12720_0_0j9 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12720_0_0v (by simp) n12720_0_0t9
private theorem n12720_0_0j4 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12720_valid endpointValue12721_valid endpointPass12720_4
private theorem n12720_0_0j10 : SpanFeatureComponent (atomOwner ⟨12720,by decide⟩) 143 (⟨507645271,707788800,by decide,by decide⟩ : ℚ) (⟨2350337,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12720_valid endpointValue12721_valid endpointPass12720_10
theorem atomReplay12720 : Numerics.SpanFeatureBounds (atomOwner ⟨12720,by decide⟩) (atomSpan ⟨12720,by decide⟩) (atomLeft ⟨12720,by decide⟩) (atomRight ⟨12720,by decide⟩) := by
  have hs : atomSpan ⟨12720,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12720,by decide⟩ = (⟨507645271,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12720,by decide⟩ = (⟨2350337,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12720_0_0j0
  · exact n12720_0_0j1
  · exact n12720_0_0j2
  · exact n12720_0_0j3
  · exact n12720_0_0j4
  · exact n12720_0_0j5
  · exact n12720_0_0j6
  · exact n12720_0_0j7
  · exact n12720_0_0j8
  · exact n12720_0_0j9
  · exact n12720_0_0j10
private theorem n12721_0_0j0 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t0
private theorem n12721_0_0j1 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t1
private theorem n12721_0_0j2 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t2
private theorem n12721_0_0j3 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t3
private theorem n12721_0_0j5 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t5
private theorem n12721_0_0j6 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12721_0_0v (fun _ => activeSpan143) n12721_0_0t6
private theorem n12721_0_0j7 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t7
private theorem n12721_0_0j8 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t8
private theorem n12721_0_0j9 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12721_0_0v (by simp) n12721_0_0t9
private theorem n12721_0_0j4 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12721_valid endpointValue12722_valid endpointPass12721_4
private theorem n12721_0_0j10 : SpanFeatureComponent (atomOwner ⟨12721,by decide⟩) 143 (⟨2350337,3276800,by decide,by decide⟩ : ℚ) (⟨507700349,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12721_valid endpointValue12722_valid endpointPass12721_10
theorem atomReplay12721 : Numerics.SpanFeatureBounds (atomOwner ⟨12721,by decide⟩) (atomSpan ⟨12721,by decide⟩) (atomLeft ⟨12721,by decide⟩) (atomRight ⟨12721,by decide⟩) := by
  have hs : atomSpan ⟨12721,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12721,by decide⟩ = (⟨2350337,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12721,by decide⟩ = (⟨507700349,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12721_0_0j0
  · exact n12721_0_0j1
  · exact n12721_0_0j2
  · exact n12721_0_0j3
  · exact n12721_0_0j4
  · exact n12721_0_0j5
  · exact n12721_0_0j6
  · exact n12721_0_0j7
  · exact n12721_0_0j8
  · exact n12721_0_0j9
  · exact n12721_0_0j10
private theorem n12722_0_0j0 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t0
private theorem n12722_0_0j1 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t1
private theorem n12722_0_0j2 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t2
private theorem n12722_0_0j3 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t3
private theorem n12722_0_0j5 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t5
private theorem n12722_0_0j6 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12722_0_0v (fun _ => activeSpan143) n12722_0_0t6
private theorem n12722_0_0j7 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t7
private theorem n12722_0_0j8 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t8
private theorem n12722_0_0j9 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12722_0_0v (by simp) n12722_0_0t9
private theorem n12722_0_0j4 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12722_valid endpointValue12723_valid endpointPass12722_4
private theorem n12722_0_0j10 : SpanFeatureComponent (atomOwner ⟨12722,by decide⟩) 143 (⟨507700349,707788800,by decide,by decide⟩ : ℚ) (⟨7933249,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12722_valid endpointValue12723_valid endpointPass12722_10
theorem atomReplay12722 : Numerics.SpanFeatureBounds (atomOwner ⟨12722,by decide⟩) (atomSpan ⟨12722,by decide⟩) (atomLeft ⟨12722,by decide⟩) (atomRight ⟨12722,by decide⟩) := by
  have hs : atomSpan ⟨12722,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12722,by decide⟩ = (⟨507700349,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12722,by decide⟩ = (⟨7933249,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12722_0_0j0
  · exact n12722_0_0j1
  · exact n12722_0_0j2
  · exact n12722_0_0j3
  · exact n12722_0_0j4
  · exact n12722_0_0j5
  · exact n12722_0_0j6
  · exact n12722_0_0j7
  · exact n12722_0_0j8
  · exact n12722_0_0j9
  · exact n12722_0_0j10
private theorem n12723_0_0j0 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t0
private theorem n12723_0_0j1 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t1
private theorem n12723_0_0j2 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t2
private theorem n12723_0_0j3 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t3
private theorem n12723_0_0j5 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t5
private theorem n12723_0_0j6 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12723_0_0v (fun _ => activeSpan143) n12723_0_0t6
private theorem n12723_0_0j7 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t7
private theorem n12723_0_0j8 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t8
private theorem n12723_0_0j9 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12723_0_0v (by simp) n12723_0_0t9
private theorem n12723_0_0j4 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12723_valid endpointValue12724_valid endpointPass12723_4
private theorem n12723_0_0j10 : SpanFeatureComponent (atomOwner ⟨12723,by decide⟩) 143 (⟨7933249,11059200,by decide,by decide⟩ : ℚ) (⟨18805761,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12723_valid endpointValue12724_valid endpointPass12723_10
theorem atomReplay12723 : Numerics.SpanFeatureBounds (atomOwner ⟨12723,by decide⟩) (atomSpan ⟨12723,by decide⟩) (atomLeft ⟨12723,by decide⟩) (atomRight ⟨12723,by decide⟩) := by
  have hs : atomSpan ⟨12723,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12723,by decide⟩ = (⟨7933249,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12723,by decide⟩ = (⟨18805761,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12723_0_0j0
  · exact n12723_0_0j1
  · exact n12723_0_0j2
  · exact n12723_0_0j3
  · exact n12723_0_0j4
  · exact n12723_0_0j5
  · exact n12723_0_0j6
  · exact n12723_0_0j7
  · exact n12723_0_0j8
  · exact n12723_0_0j9
  · exact n12723_0_0j10
private theorem n12724_0_0j0 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t0
private theorem n12724_0_0j1 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t1
private theorem n12724_0_0j2 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t2
private theorem n12724_0_0j3 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t3
private theorem n12724_0_0j5 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t5
private theorem n12724_0_0j6 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12724_0_0v (fun _ => activeSpan143) n12724_0_0t6
private theorem n12724_0_0j7 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t7
private theorem n12724_0_0j8 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t8
private theorem n12724_0_0j9 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12724_0_0v (by simp) n12724_0_0t9
private theorem n12724_0_0j4 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12724_valid endpointValue12725_valid endpointPass12724_4
private theorem n12724_0_0j10 : SpanFeatureComponent (atomOwner ⟨12724,by decide⟩) 143 (⟨18805761,26214400,by decide,by decide⟩ : ℚ) (⟨63472897,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12724_valid endpointValue12725_valid endpointPass12724_10
theorem atomReplay12724 : Numerics.SpanFeatureBounds (atomOwner ⟨12724,by decide⟩) (atomSpan ⟨12724,by decide⟩) (atomLeft ⟨12724,by decide⟩) (atomRight ⟨12724,by decide⟩) := by
  have hs : atomSpan ⟨12724,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12724,by decide⟩ = (⟨18805761,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12724,by decide⟩ = (⟨63472897,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12724_0_0j0
  · exact n12724_0_0j1
  · exact n12724_0_0j2
  · exact n12724_0_0j3
  · exact n12724_0_0j4
  · exact n12724_0_0j5
  · exact n12724_0_0j6
  · exact n12724_0_0j7
  · exact n12724_0_0j8
  · exact n12724_0_0j9
  · exact n12724_0_0j10
private theorem n12725_0_0j0 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t0
private theorem n12725_0_0j1 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t1
private theorem n12725_0_0j2 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t2
private theorem n12725_0_0j3 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t3
private theorem n12725_0_0j5 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t5
private theorem n12725_0_0j6 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12725_0_0v (fun _ => activeSpan143) n12725_0_0t6
private theorem n12725_0_0j7 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t7
private theorem n12725_0_0j8 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t8
private theorem n12725_0_0j9 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12725_0_0v (by simp) n12725_0_0t9
private theorem n12725_0_0j4 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12725_valid endpointValue12726_valid endpointPass12725_4
private theorem n12725_0_0j10 : SpanFeatureComponent (atomOwner ⟨12725,by decide⟩) 143 (⟨63472897,88473600,by decide,by decide⟩ : ℚ) (⟨507810817,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12725_valid endpointValue12726_valid endpointPass12725_10
theorem atomReplay12725 : Numerics.SpanFeatureBounds (atomOwner ⟨12725,by decide⟩) (atomSpan ⟨12725,by decide⟩) (atomLeft ⟨12725,by decide⟩) (atomRight ⟨12725,by decide⟩) := by
  have hs : atomSpan ⟨12725,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12725,by decide⟩ = (⟨63472897,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12725,by decide⟩ = (⟨507810817,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12725_0_0j0
  · exact n12725_0_0j1
  · exact n12725_0_0j2
  · exact n12725_0_0j3
  · exact n12725_0_0j4
  · exact n12725_0_0j5
  · exact n12725_0_0j6
  · exact n12725_0_0j7
  · exact n12725_0_0j8
  · exact n12725_0_0j9
  · exact n12725_0_0j10
private theorem n12726_0_0j0 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t0
private theorem n12726_0_0j1 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t1
private theorem n12726_0_0j2 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t2
private theorem n12726_0_0j3 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t3
private theorem n12726_0_0j5 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t5
private theorem n12726_0_0j6 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12726_0_0v (fun _ => activeSpan143) n12726_0_0t6
private theorem n12726_0_0j7 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t7
private theorem n12726_0_0j8 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t8
private theorem n12726_0_0j9 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12726_0_0v (by simp) n12726_0_0t9
private theorem n12726_0_0j4 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12726_valid endpointValue12727_valid endpointPass12726_4
private theorem n12726_0_0j10 : SpanFeatureComponent (atomOwner ⟨12726,by decide⟩) 143 (⟨507810817,707788800,by decide,by decide⟩ : ℚ) (⟨287,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12726_valid endpointValue12727_valid endpointPass12726_10
theorem atomReplay12726 : Numerics.SpanFeatureBounds (atomOwner ⟨12726,by decide⟩) (atomSpan ⟨12726,by decide⟩) (atomLeft ⟨12726,by decide⟩) (atomRight ⟨12726,by decide⟩) := by
  have hs : atomSpan ⟨12726,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12726,by decide⟩ = (⟨507810817,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12726,by decide⟩ = (⟨287,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12726_0_0j0
  · exact n12726_0_0j1
  · exact n12726_0_0j2
  · exact n12726_0_0j3
  · exact n12726_0_0j4
  · exact n12726_0_0j5
  · exact n12726_0_0j6
  · exact n12726_0_0j7
  · exact n12726_0_0j8
  · exact n12726_0_0j9
  · exact n12726_0_0j10
private theorem n12727_0_0j0 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t0
private theorem n12727_0_0j1 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t1
private theorem n12727_0_0j2 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t2
private theorem n12727_0_0j3 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t3
private theorem n12727_0_0j5 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t5
private theorem n12727_0_0j6 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12727_0_0v (fun _ => activeSpan143) n12727_0_0t6
private theorem n12727_0_0j7 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t7
private theorem n12727_0_0j8 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t8
private theorem n12727_0_0j9 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12727_0_0v (by simp) n12727_0_0t9
private theorem n12727_0_0j4 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12727_valid endpointValue12728_valid endpointPass12727_4
private theorem n12727_0_0j10 : SpanFeatureComponent (atomOwner ⟨12727,by decide⟩) 143 (⟨287,400,by decide,by decide⟩ : ℚ) (⟨507866111,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12727_valid endpointValue12728_valid endpointPass12727_10
theorem atomReplay12727 : Numerics.SpanFeatureBounds (atomOwner ⟨12727,by decide⟩) (atomSpan ⟨12727,by decide⟩) (atomLeft ⟨12727,by decide⟩) (atomRight ⟨12727,by decide⟩) := by
  have hs : atomSpan ⟨12727,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12727,by decide⟩ = (⟨287,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12727,by decide⟩ = (⟨507866111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12727_0_0j0
  · exact n12727_0_0j1
  · exact n12727_0_0j2
  · exact n12727_0_0j3
  · exact n12727_0_0j4
  · exact n12727_0_0j5
  · exact n12727_0_0j6
  · exact n12727_0_0j7
  · exact n12727_0_0j8
  · exact n12727_0_0j9
  · exact n12727_0_0j10
private theorem n12728_0_0j0 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t0
private theorem n12728_0_0j1 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t1
private theorem n12728_0_0j2 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t2
private theorem n12728_0_0j3 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t3
private theorem n12728_0_0j5 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t5
private theorem n12728_0_0j6 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12728_0_0v (fun _ => activeSpan143) n12728_0_0t6
private theorem n12728_0_0j7 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t7
private theorem n12728_0_0j8 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t8
private theorem n12728_0_0j9 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12728_0_0v (by simp) n12728_0_0t9
private theorem n12728_0_0j4 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12728_valid endpointValue12729_valid endpointPass12728_4
private theorem n12728_0_0j10 : SpanFeatureComponent (atomOwner ⟨12728,by decide⟩) 143 (⟨507866111,707788800,by decide,by decide⟩ : ℚ) (⟨63486719,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12728_valid endpointValue12729_valid endpointPass12728_10
theorem atomReplay12728 : Numerics.SpanFeatureBounds (atomOwner ⟨12728,by decide⟩) (atomSpan ⟨12728,by decide⟩) (atomLeft ⟨12728,by decide⟩) (atomRight ⟨12728,by decide⟩) := by
  have hs : atomSpan ⟨12728,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12728,by decide⟩ = (⟨507866111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12728,by decide⟩ = (⟨63486719,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12728_0_0j0
  · exact n12728_0_0j1
  · exact n12728_0_0j2
  · exact n12728_0_0j3
  · exact n12728_0_0j4
  · exact n12728_0_0j5
  · exact n12728_0_0j6
  · exact n12728_0_0j7
  · exact n12728_0_0j8
  · exact n12728_0_0j9
  · exact n12728_0_0j10
private theorem n12729_0_0j0 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t0
private theorem n12729_0_0j1 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t1
private theorem n12729_0_0j2 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t2
private theorem n12729_0_0j3 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t3
private theorem n12729_0_0j5 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t5
private theorem n12729_0_0j6 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12729_0_0v (fun _ => activeSpan143) n12729_0_0t6
private theorem n12729_0_0j7 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t7
private theorem n12729_0_0j8 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t8
private theorem n12729_0_0j9 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12729_0_0v (by simp) n12729_0_0t9
private theorem n12729_0_0j4 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12729_valid endpointValue12730_valid endpointPass12729_4
private theorem n12729_0_0j10 : SpanFeatureComponent (atomOwner ⟨12729,by decide⟩) 143 (⟨63486719,88473600,by decide,by decide⟩ : ℚ) (⟨18811903,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12729_valid endpointValue12730_valid endpointPass12729_10
theorem atomReplay12729 : Numerics.SpanFeatureBounds (atomOwner ⟨12729,by decide⟩) (atomSpan ⟨12729,by decide⟩) (atomLeft ⟨12729,by decide⟩) (atomRight ⟨12729,by decide⟩) := by
  have hs : atomSpan ⟨12729,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12729,by decide⟩ = (⟨63486719,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12729,by decide⟩ = (⟨18811903,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12729_0_0j0
  · exact n12729_0_0j1
  · exact n12729_0_0j2
  · exact n12729_0_0j3
  · exact n12729_0_0j4
  · exact n12729_0_0j5
  · exact n12729_0_0j6
  · exact n12729_0_0j7
  · exact n12729_0_0j8
  · exact n12729_0_0j9
  · exact n12729_0_0j10
private theorem n12730_0_0j0 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t0
private theorem n12730_0_0j1 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t1
private theorem n12730_0_0j2 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t2
private theorem n12730_0_0j3 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t3
private theorem n12730_0_0j5 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t5
private theorem n12730_0_0j6 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12730_0_0v (fun _ => activeSpan143) n12730_0_0t6
private theorem n12730_0_0j7 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t7
private theorem n12730_0_0j8 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t8
private theorem n12730_0_0j9 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12730_0_0v (by simp) n12730_0_0t9
private theorem n12730_0_0j4 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12730_valid endpointValue12731_valid endpointPass12730_4
private theorem n12730_0_0j10 : SpanFeatureComponent (atomOwner ⟨12730,by decide⟩) 143 (⟨18811903,26214400,by decide,by decide⟩ : ℚ) (⟨7936703,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12730_valid endpointValue12731_valid endpointPass12730_10
theorem atomReplay12730 : Numerics.SpanFeatureBounds (atomOwner ⟨12730,by decide⟩) (atomSpan ⟨12730,by decide⟩) (atomLeft ⟨12730,by decide⟩) (atomRight ⟨12730,by decide⟩) := by
  have hs : atomSpan ⟨12730,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12730,by decide⟩ = (⟨18811903,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12730,by decide⟩ = (⟨7936703,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12730_0_0j0
  · exact n12730_0_0j1
  · exact n12730_0_0j2
  · exact n12730_0_0j3
  · exact n12730_0_0j4
  · exact n12730_0_0j5
  · exact n12730_0_0j6
  · exact n12730_0_0j7
  · exact n12730_0_0j8
  · exact n12730_0_0j9
  · exact n12730_0_0j10
private theorem n12731_0_0j0 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t0
private theorem n12731_0_0j1 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t1
private theorem n12731_0_0j2 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t2
private theorem n12731_0_0j3 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t3
private theorem n12731_0_0j5 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t5
private theorem n12731_0_0j6 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12731_0_0v (fun _ => activeSpan143) n12731_0_0t6
private theorem n12731_0_0j7 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t7
private theorem n12731_0_0j8 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t8
private theorem n12731_0_0j9 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12731_0_0v (by simp) n12731_0_0t9
private theorem n12731_0_0j4 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12731_valid endpointValue12732_valid endpointPass12731_4
private theorem n12731_0_0j10 : SpanFeatureComponent (atomOwner ⟨12731,by decide⟩) 143 (⟨7936703,11059200,by decide,by decide⟩ : ℚ) (⟨507976579,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12731_valid endpointValue12732_valid endpointPass12731_10
theorem atomReplay12731 : Numerics.SpanFeatureBounds (atomOwner ⟨12731,by decide⟩) (atomSpan ⟨12731,by decide⟩) (atomLeft ⟨12731,by decide⟩) (atomRight ⟨12731,by decide⟩) := by
  have hs : atomSpan ⟨12731,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12731,by decide⟩ = (⟨7936703,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12731,by decide⟩ = (⟨507976579,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12731_0_0j0
  · exact n12731_0_0j1
  · exact n12731_0_0j2
  · exact n12731_0_0j3
  · exact n12731_0_0j4
  · exact n12731_0_0j5
  · exact n12731_0_0j6
  · exact n12731_0_0j7
  · exact n12731_0_0j8
  · exact n12731_0_0j9
  · exact n12731_0_0j10
private theorem n12732_0_0j0 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t0
private theorem n12732_0_0j1 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t1
private theorem n12732_0_0j2 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t2
private theorem n12732_0_0j3 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t3
private theorem n12732_0_0j5 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t5
private theorem n12732_0_0j6 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12732_0_0v (fun _ => activeSpan143) n12732_0_0t6
private theorem n12732_0_0j7 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t7
private theorem n12732_0_0j8 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t8
private theorem n12732_0_0j9 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12732_0_0v (by simp) n12732_0_0t9
private theorem n12732_0_0j4 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12732_valid endpointValue12733_valid endpointPass12732_4
private theorem n12732_0_0j10 : SpanFeatureComponent (atomOwner ⟨12732,by decide⟩) 143 (⟨507976579,707788800,by decide,by decide⟩ : ℚ) (⟨2351871,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12732_valid endpointValue12733_valid endpointPass12732_10
theorem atomReplay12732 : Numerics.SpanFeatureBounds (atomOwner ⟨12732,by decide⟩) (atomSpan ⟨12732,by decide⟩) (atomLeft ⟨12732,by decide⟩) (atomRight ⟨12732,by decide⟩) := by
  have hs : atomSpan ⟨12732,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12732,by decide⟩ = (⟨507976579,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12732,by decide⟩ = (⟨2351871,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12732_0_0j0
  · exact n12732_0_0j1
  · exact n12732_0_0j2
  · exact n12732_0_0j3
  · exact n12732_0_0j4
  · exact n12732_0_0j5
  · exact n12732_0_0j6
  · exact n12732_0_0j7
  · exact n12732_0_0j8
  · exact n12732_0_0j9
  · exact n12732_0_0j10
private theorem n12733_0_0j0 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t0
private theorem n12733_0_0j1 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t1
private theorem n12733_0_0j2 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t2
private theorem n12733_0_0j3 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t3
private theorem n12733_0_0j5 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t5
private theorem n12733_0_0j6 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12733_0_0v (fun _ => activeSpan143) n12733_0_0t6
private theorem n12733_0_0j7 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t7
private theorem n12733_0_0j8 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t8
private theorem n12733_0_0j9 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12733_0_0v (by simp) n12733_0_0t9
private theorem n12733_0_0j4 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12733_valid endpointValue12734_valid endpointPass12733_4
private theorem n12733_0_0j10 : SpanFeatureComponent (atomOwner ⟨12733,by decide⟩) 143 (⟨2351871,3276800,by decide,by decide⟩ : ℚ) (⟨508031657,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12733_valid endpointValue12734_valid endpointPass12733_10
theorem atomReplay12733 : Numerics.SpanFeatureBounds (atomOwner ⟨12733,by decide⟩) (atomSpan ⟨12733,by decide⟩) (atomLeft ⟨12733,by decide⟩) (atomRight ⟨12733,by decide⟩) := by
  have hs : atomSpan ⟨12733,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12733,by decide⟩ = (⟨2351871,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12733,by decide⟩ = (⟨508031657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12733_0_0j0
  · exact n12733_0_0j1
  · exact n12733_0_0j2
  · exact n12733_0_0j3
  · exact n12733_0_0j4
  · exact n12733_0_0j5
  · exact n12733_0_0j6
  · exact n12733_0_0j7
  · exact n12733_0_0j8
  · exact n12733_0_0j9
  · exact n12733_0_0j10
private theorem n12734_0_0j0 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t0
private theorem n12734_0_0j1 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t1
private theorem n12734_0_0j2 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t2
private theorem n12734_0_0j3 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t3
private theorem n12734_0_0j5 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t5
private theorem n12734_0_0j6 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12734_0_0v (fun _ => activeSpan143) n12734_0_0t6
private theorem n12734_0_0j7 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t7
private theorem n12734_0_0j8 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t8
private theorem n12734_0_0j9 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12734_0_0v (by simp) n12734_0_0t9
private theorem n12734_0_0j4 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12734_valid endpointValue12735_valid endpointPass12734_4
private theorem n12734_0_0j10 : SpanFeatureComponent (atomOwner ⟨12734,by decide⟩) 143 (⟨508031657,707788800,by decide,by decide⟩ : ℚ) (⟨992303,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12734_valid endpointValue12735_valid endpointPass12734_10
theorem atomReplay12734 : Numerics.SpanFeatureBounds (atomOwner ⟨12734,by decide⟩) (atomSpan ⟨12734,by decide⟩) (atomLeft ⟨12734,by decide⟩) (atomRight ⟨12734,by decide⟩) := by
  have hs : atomSpan ⟨12734,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12734,by decide⟩ = (⟨508031657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12734,by decide⟩ = (⟨992303,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12734_0_0j0
  · exact n12734_0_0j1
  · exact n12734_0_0j2
  · exact n12734_0_0j3
  · exact n12734_0_0j4
  · exact n12734_0_0j5
  · exact n12734_0_0j6
  · exact n12734_0_0j7
  · exact n12734_0_0j8
  · exact n12734_0_0j9
  · exact n12734_0_0j10
private theorem n12735_0_0j0 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t0
private theorem n12735_0_0j1 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t1
private theorem n12735_0_0j2 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t2
private theorem n12735_0_0j3 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t3
private theorem n12735_0_0j5 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t5
private theorem n12735_0_0j6 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12735_0_0v (fun _ => activeSpan143) n12735_0_0t6
private theorem n12735_0_0j7 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t7
private theorem n12735_0_0j8 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t8
private theorem n12735_0_0j9 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12735_0_0v (by simp) n12735_0_0t9
private theorem n12735_0_0j4 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12735_valid endpointValue12736_valid endpointPass12735_4
private theorem n12735_0_0j10 : SpanFeatureComponent (atomOwner ⟨12735,by decide⟩) 143 (⟨992303,1382400,by decide,by decide⟩ : ℚ) (⟨18818021,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12735_valid endpointValue12736_valid endpointPass12735_10
theorem atomReplay12735 : Numerics.SpanFeatureBounds (atomOwner ⟨12735,by decide⟩) (atomSpan ⟨12735,by decide⟩) (atomLeft ⟨12735,by decide⟩) (atomRight ⟨12735,by decide⟩) := by
  have hs : atomSpan ⟨12735,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12735,by decide⟩ = (⟨992303,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12735,by decide⟩ = (⟨18818021,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12735_0_0j0
  · exact n12735_0_0j1
  · exact n12735_0_0j2
  · exact n12735_0_0j3
  · exact n12735_0_0j4
  · exact n12735_0_0j5
  · exact n12735_0_0j6
  · exact n12735_0_0j7
  · exact n12735_0_0j8
  · exact n12735_0_0j9
  · exact n12735_0_0j10

theorem replayPart397 : CoversIndices AtomReplayed 12704 12736 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12704 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12704
  · intro h
    exact atomReplay12705
  · intro h
    exact atomReplay12706
  · intro h
    exact atomReplay12707
  · intro h
    exact atomReplay12708
  · intro h
    exact atomReplay12709
  · intro h
    exact atomReplay12710
  · intro h
    exact atomReplay12711
  · intro h
    exact atomReplay12712
  · intro h
    exact atomReplay12713
  · intro h
    exact atomReplay12714
  · intro h
    exact atomReplay12715
  · intro h
    exact atomReplay12716
  · intro h
    exact atomReplay12717
  · intro h
    exact atomReplay12718
  · intro h
    exact atomReplay12719
  · intro h
    exact atomReplay12720
  · intro h
    exact atomReplay12721
  · intro h
    exact atomReplay12722
  · intro h
    exact atomReplay12723
  · intro h
    exact atomReplay12724
  · intro h
    exact atomReplay12725
  · intro h
    exact atomReplay12726
  · intro h
    exact atomReplay12727
  · intro h
    exact atomReplay12728
  · intro h
    exact atomReplay12729
  · intro h
    exact atomReplay12730
  · intro h
    exact atomReplay12731
  · intro h
    exact atomReplay12732
  · intro h
    exact atomReplay12733
  · intro h
    exact atomReplay12734
  · intro h
    exact atomReplay12735
end Frankl.CertificateFeature
