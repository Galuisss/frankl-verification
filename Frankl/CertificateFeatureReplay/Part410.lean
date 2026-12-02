import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part410
import Frankl.CertificateFeatureReplay.Part408
import Frankl.CertificateActiveSets.Part049
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part026
import Frankl.CertificateDerivativeRegions.Part045
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n13120_0_0j0 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t0
private theorem n13120_0_0j1 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t1
private theorem n13120_0_0j2 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t2
private theorem n13120_0_0j3 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t3
private theorem n13120_0_0j5 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t5
private theorem n13120_0_0j6 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13120_0_0v (fun _ => activeSpan198) n13120_0_0t6
private theorem n13120_0_0j7 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t7
private theorem n13120_0_0j8 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t8
private theorem n13120_0_0j9 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13120_0_0v (by simp) n13120_0_0t9
private theorem n13120_0_0j4 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13120_valid endpointValue13121_valid endpointPass13120_4
private theorem n13120_0_0j10 : SpanFeatureComponent (atomOwner ⟨13120,by decide⟩) 198 (⟨702945487,707788800,by decide,by decide⟩ : ℚ) (⟨3254501,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13120_valid endpointValue13121_valid endpointPass13120_10
theorem atomReplay13120 : Numerics.SpanFeatureBounds (atomOwner ⟨13120,by decide⟩) (atomSpan ⟨13120,by decide⟩) (atomLeft ⟨13120,by decide⟩) (atomRight ⟨13120,by decide⟩) := by
  have hs : atomSpan ⟨13120,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13120,by decide⟩ = (⟨702945487,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13120,by decide⟩ = (⟨3254501,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13120_0_0j0
  · exact n13120_0_0j1
  · exact n13120_0_0j2
  · exact n13120_0_0j3
  · exact n13120_0_0j4
  · exact n13120_0_0j5
  · exact n13120_0_0j6
  · exact n13120_0_0j7
  · exact n13120_0_0j8
  · exact n13120_0_0j9
  · exact n13120_0_0j10
private theorem n13121_0_0j0 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t0
private theorem n13121_0_0j1 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t1
private theorem n13121_0_0j2 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t2
private theorem n13121_0_0j3 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t3
private theorem n13121_0_0j5 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t5
private theorem n13121_0_0j6 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13121_0_0v (fun _ => activeSpan198) n13121_0_0t6
private theorem n13121_0_0j7 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t7
private theorem n13121_0_0j8 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t8
private theorem n13121_0_0j9 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13121_0_0v (by simp) n13121_0_0t9
private theorem n13121_0_0j4 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13121_valid endpointValue13122_valid endpointPass13121_4
private theorem n13121_0_0j10 : SpanFeatureComponent (atomOwner ⟨13121,by decide⟩) 198 (⟨3254501,3276800,by decide,by decide⟩ : ℚ) (⟨702998837,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13121_valid endpointValue13122_valid endpointPass13121_10
theorem atomReplay13121 : Numerics.SpanFeatureBounds (atomOwner ⟨13121,by decide⟩) (atomSpan ⟨13121,by decide⟩) (atomLeft ⟨13121,by decide⟩) (atomRight ⟨13121,by decide⟩) := by
  have hs : atomSpan ⟨13121,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13121,by decide⟩ = (⟨3254501,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13121,by decide⟩ = (⟨702998837,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13121_0_0j0
  · exact n13121_0_0j1
  · exact n13121_0_0j2
  · exact n13121_0_0j3
  · exact n13121_0_0j4
  · exact n13121_0_0j5
  · exact n13121_0_0j6
  · exact n13121_0_0j7
  · exact n13121_0_0j8
  · exact n13121_0_0j9
  · exact n13121_0_0j10
private theorem n13122_0_0j0 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t0
private theorem n13122_0_0j1 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t1
private theorem n13122_0_0j2 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t2
private theorem n13122_0_0j3 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t3
private theorem n13122_0_0j5 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t5
private theorem n13122_0_0j6 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13122_0_0v (fun _ => activeSpan198) n13122_0_0t6
private theorem n13122_0_0j7 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t7
private theorem n13122_0_0j8 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t8
private theorem n13122_0_0j9 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13122_0_0v (by simp) n13122_0_0t9
private theorem n13122_0_0j4 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13122_valid endpointValue13123_valid endpointPass13122_4
private theorem n13122_0_0j10 : SpanFeatureComponent (atomOwner ⟨13122,by decide⟩) 198 (⟨702998837,707788800,by decide,by decide⟩ : ℚ) (⟨10984771,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13122_valid endpointValue13123_valid endpointPass13122_10
theorem atomReplay13122 : Numerics.SpanFeatureBounds (atomOwner ⟨13122,by decide⟩) (atomSpan ⟨13122,by decide⟩) (atomLeft ⟨13122,by decide⟩) (atomRight ⟨13122,by decide⟩) := by
  have hs : atomSpan ⟨13122,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13122,by decide⟩ = (⟨702998837,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13122,by decide⟩ = (⟨10984771,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13122_0_0j0
  · exact n13122_0_0j1
  · exact n13122_0_0j2
  · exact n13122_0_0j3
  · exact n13122_0_0j4
  · exact n13122_0_0j5
  · exact n13122_0_0j6
  · exact n13122_0_0j7
  · exact n13122_0_0j8
  · exact n13122_0_0j9
  · exact n13122_0_0j10
private theorem n13123_0_0j0 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t0
private theorem n13123_0_0j1 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t1
private theorem n13123_0_0j2 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t2
private theorem n13123_0_0j3 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t3
private theorem n13123_0_0j5 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t5
private theorem n13123_0_0j6 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13123_0_0v (fun _ => activeSpan198) n13123_0_0t6
private theorem n13123_0_0j7 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t7
private theorem n13123_0_0j8 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t8
private theorem n13123_0_0j9 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13123_0_0v (by simp) n13123_0_0t9
private theorem n13123_0_0j4 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13123_valid endpointValue13124_valid endpointPass13123_4
private theorem n13123_0_0j10 : SpanFeatureComponent (atomOwner ⟨13123,by decide⟩) 198 (⟨10984771,11059200,by decide,by decide⟩ : ℚ) (⟨26038953,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13123_valid endpointValue13124_valid endpointPass13123_10
theorem atomReplay13123 : Numerics.SpanFeatureBounds (atomOwner ⟨13123,by decide⟩) (atomSpan ⟨13123,by decide⟩) (atomLeft ⟨13123,by decide⟩) (atomRight ⟨13123,by decide⟩) := by
  have hs : atomSpan ⟨13123,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13123,by decide⟩ = (⟨10984771,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13123,by decide⟩ = (⟨26038953,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13123_0_0j0
  · exact n13123_0_0j1
  · exact n13123_0_0j2
  · exact n13123_0_0j3
  · exact n13123_0_0j4
  · exact n13123_0_0j5
  · exact n13123_0_0j6
  · exact n13123_0_0j7
  · exact n13123_0_0j8
  · exact n13123_0_0j9
  · exact n13123_0_0j10
private theorem n13124_0_0j0 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t0
private theorem n13124_0_0j1 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t1
private theorem n13124_0_0j2 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t2
private theorem n13124_0_0j3 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t3
private theorem n13124_0_0j5 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t5
private theorem n13124_0_0j6 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13124_0_0v (fun _ => activeSpan198) n13124_0_0t6
private theorem n13124_0_0j7 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t7
private theorem n13124_0_0j8 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t8
private theorem n13124_0_0j9 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13124_0_0v (by simp) n13124_0_0t9
private theorem n13124_0_0j4 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13124_valid endpointValue13125_valid endpointPass13124_4
private theorem n13124_0_0j10 : SpanFeatureComponent (atomOwner ⟨13124,by decide⟩) 198 (⟨26038953,26214400,by decide,by decide⟩ : ℚ) (⟨87884749,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13124_valid endpointValue13125_valid endpointPass13124_10
theorem atomReplay13124 : Numerics.SpanFeatureBounds (atomOwner ⟨13124,by decide⟩) (atomSpan ⟨13124,by decide⟩) (atomLeft ⟨13124,by decide⟩) (atomRight ⟨13124,by decide⟩) := by
  have hs : atomSpan ⟨13124,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13124,by decide⟩ = (⟨26038953,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13124,by decide⟩ = (⟨87884749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13124_0_0j0
  · exact n13124_0_0j1
  · exact n13124_0_0j2
  · exact n13124_0_0j3
  · exact n13124_0_0j4
  · exact n13124_0_0j5
  · exact n13124_0_0j6
  · exact n13124_0_0j7
  · exact n13124_0_0j8
  · exact n13124_0_0j9
  · exact n13124_0_0j10
private theorem n13125_0_0j0 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t0
private theorem n13125_0_0j1 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t1
private theorem n13125_0_0j2 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t2
private theorem n13125_0_0j3 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t3
private theorem n13125_0_0j5 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t5
private theorem n13125_0_0j6 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13125_0_0v (fun _ => activeSpan198) n13125_0_0t6
private theorem n13125_0_0j7 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t7
private theorem n13125_0_0j8 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t8
private theorem n13125_0_0j9 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13125_0_0v (by simp) n13125_0_0t9
private theorem n13125_0_0j4 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13125_valid endpointValue13126_valid endpointPass13125_4
private theorem n13125_0_0j10 : SpanFeatureComponent (atomOwner ⟨13125,by decide⟩) 198 (⟨87884749,88473600,by decide,by decide⟩ : ℚ) (⟨703104121,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13125_valid endpointValue13126_valid endpointPass13125_10
theorem atomReplay13125 : Numerics.SpanFeatureBounds (atomOwner ⟨13125,by decide⟩) (atomSpan ⟨13125,by decide⟩) (atomLeft ⟨13125,by decide⟩) (atomRight ⟨13125,by decide⟩) := by
  have hs : atomSpan ⟨13125,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13125,by decide⟩ = (⟨87884749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13125,by decide⟩ = (⟨703104121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13125_0_0j0
  · exact n13125_0_0j1
  · exact n13125_0_0j2
  · exact n13125_0_0j3
  · exact n13125_0_0j4
  · exact n13125_0_0j5
  · exact n13125_0_0j6
  · exact n13125_0_0j7
  · exact n13125_0_0j8
  · exact n13125_0_0j9
  · exact n13125_0_0j10
private theorem n13126_0_0j0 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t0
private theorem n13126_0_0j1 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t1
private theorem n13126_0_0j2 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t2
private theorem n13126_0_0j3 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t3
private theorem n13126_0_0j5 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t5
private theorem n13126_0_0j6 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13126_0_0v (fun _ => activeSpan198) n13126_0_0t6
private theorem n13126_0_0j7 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t7
private theorem n13126_0_0j8 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t8
private theorem n13126_0_0j9 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13126_0_0v (by simp) n13126_0_0t9
private theorem n13126_0_0j4 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13126_valid endpointValue13127_valid endpointPass13126_4
private theorem n13126_0_0j10 : SpanFeatureComponent (atomOwner ⟨13126,by decide⟩) 198 (⟨703104121,707788800,by decide,by decide⟩ : ℚ) (⟨50863,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13126_valid endpointValue13127_valid endpointPass13126_10
theorem atomReplay13126 : Numerics.SpanFeatureBounds (atomOwner ⟨13126,by decide⟩) (atomSpan ⟨13126,by decide⟩) (atomLeft ⟨13126,by decide⟩) (atomRight ⟨13126,by decide⟩) := by
  have hs : atomSpan ⟨13126,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13126,by decide⟩ = (⟨703104121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13126,by decide⟩ = (⟨50863,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13126_0_0j0
  · exact n13126_0_0j1
  · exact n13126_0_0j2
  · exact n13126_0_0j3
  · exact n13126_0_0j4
  · exact n13126_0_0j5
  · exact n13126_0_0j6
  · exact n13126_0_0j7
  · exact n13126_0_0j8
  · exact n13126_0_0j9
  · exact n13126_0_0j10
private theorem n13127_0_0j0 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t0
private theorem n13127_0_0j1 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t1
private theorem n13127_0_0j2 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t2
private theorem n13127_0_0j3 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t3
private theorem n13127_0_0j5 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t5
private theorem n13127_0_0j6 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13127_0_0v (fun _ => activeSpan198) n13127_0_0t6
private theorem n13127_0_0j7 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t7
private theorem n13127_0_0j8 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t8
private theorem n13127_0_0j9 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13127_0_0v (by simp) n13127_0_0t9
private theorem n13127_0_0j4 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13127_valid endpointValue13128_valid endpointPass13127_4
private theorem n13127_0_0j10 : SpanFeatureComponent (atomOwner ⟨13127,by decide⟩) 198 (⟨50863,51200,by decide,by decide⟩ : ℚ) (⟨703155959,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13127_valid endpointValue13128_valid endpointPass13127_10
theorem atomReplay13127 : Numerics.SpanFeatureBounds (atomOwner ⟨13127,by decide⟩) (atomSpan ⟨13127,by decide⟩) (atomLeft ⟨13127,by decide⟩) (atomRight ⟨13127,by decide⟩) := by
  have hs : atomSpan ⟨13127,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13127,by decide⟩ = (⟨50863,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13127,by decide⟩ = (⟨703155959,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13127_0_0j0
  · exact n13127_0_0j1
  · exact n13127_0_0j2
  · exact n13127_0_0j3
  · exact n13127_0_0j4
  · exact n13127_0_0j5
  · exact n13127_0_0j6
  · exact n13127_0_0j7
  · exact n13127_0_0j8
  · exact n13127_0_0j9
  · exact n13127_0_0j10
private theorem n13128_0_0j0 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t0
private theorem n13128_0_0j1 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t1
private theorem n13128_0_0j2 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t2
private theorem n13128_0_0j3 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t3
private theorem n13128_0_0j5 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t5
private theorem n13128_0_0j6 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13128_0_0v (fun _ => activeSpan198) n13128_0_0t6
private theorem n13128_0_0j7 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t7
private theorem n13128_0_0j8 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t8
private theorem n13128_0_0j9 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13128_0_0v (by simp) n13128_0_0t9
private theorem n13128_0_0j4 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13128_valid endpointValue13129_valid endpointPass13128_4
private theorem n13128_0_0j10 : SpanFeatureComponent (atomOwner ⟨13128,by decide⟩) 198 (⟨703155959,707788800,by decide,by decide⟩ : ℚ) (⟨87897707,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13128_valid endpointValue13129_valid endpointPass13128_10
theorem atomReplay13128 : Numerics.SpanFeatureBounds (atomOwner ⟨13128,by decide⟩) (atomSpan ⟨13128,by decide⟩) (atomLeft ⟨13128,by decide⟩) (atomRight ⟨13128,by decide⟩) := by
  have hs : atomSpan ⟨13128,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13128,by decide⟩ = (⟨703155959,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13128,by decide⟩ = (⟨87897707,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13128_0_0j0
  · exact n13128_0_0j1
  · exact n13128_0_0j2
  · exact n13128_0_0j3
  · exact n13128_0_0j4
  · exact n13128_0_0j5
  · exact n13128_0_0j6
  · exact n13128_0_0j7
  · exact n13128_0_0j8
  · exact n13128_0_0j9
  · exact n13128_0_0j10
private theorem n13129_0_0j0 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t0
private theorem n13129_0_0j1 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t1
private theorem n13129_0_0j2 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t2
private theorem n13129_0_0j3 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t3
private theorem n13129_0_0j5 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t5
private theorem n13129_0_0j6 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13129_0_0v (fun _ => activeSpan198) n13129_0_0t6
private theorem n13129_0_0j7 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t7
private theorem n13129_0_0j8 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t8
private theorem n13129_0_0j9 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13129_0_0v (by simp) n13129_0_0t9
private theorem n13129_0_0j4 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13129_valid endpointValue13130_valid endpointPass13129_4
private theorem n13129_0_0j10 : SpanFeatureComponent (atomOwner ⟨13129,by decide⟩) 198 (⟨87897707,88473600,by decide,by decide⟩ : ℚ) (⟨10988009,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13129_valid endpointValue13130_valid endpointPass13129_10
theorem atomReplay13129 : Numerics.SpanFeatureBounds (atomOwner ⟨13129,by decide⟩) (atomSpan ⟨13129,by decide⟩) (atomLeft ⟨13129,by decide⟩) (atomRight ⟨13129,by decide⟩) := by
  have hs : atomSpan ⟨13129,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13129,by decide⟩ = (⟨87897707,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13129,by decide⟩ = (⟨10988009,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13129_0_0j0
  · exact n13129_0_0j1
  · exact n13129_0_0j2
  · exact n13129_0_0j3
  · exact n13129_0_0j4
  · exact n13129_0_0j5
  · exact n13129_0_0j6
  · exact n13129_0_0j7
  · exact n13129_0_0j8
  · exact n13129_0_0j9
  · exact n13129_0_0j10
private theorem n13130_0_0j0 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t0
private theorem n13130_0_0j1 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t1
private theorem n13130_0_0j2 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t2
private theorem n13130_0_0j3 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t3
private theorem n13130_0_0j5 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t5
private theorem n13130_0_0j6 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13130_0_0v (fun _ => activeSpan198) n13130_0_0t6
private theorem n13130_0_0j7 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t7
private theorem n13130_0_0j8 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t8
private theorem n13130_0_0j9 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13130_0_0v (by simp) n13130_0_0t9
private theorem n13130_0_0j4 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13130_valid endpointValue13131_valid endpointPass13130_4
private theorem n13130_0_0j10 : SpanFeatureComponent (atomOwner ⟨13130,by decide⟩) 198 (⟨10988009,11059200,by decide,by decide⟩ : ℚ) (⟨3255939,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13130_valid endpointValue13131_valid endpointPass13130_10
theorem atomReplay13130 : Numerics.SpanFeatureBounds (atomOwner ⟨13130,by decide⟩) (atomSpan ⟨13130,by decide⟩) (atomLeft ⟨13130,by decide⟩) (atomRight ⟨13130,by decide⟩) := by
  have hs : atomSpan ⟨13130,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13130,by decide⟩ = (⟨10988009,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13130,by decide⟩ = (⟨3255939,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13130_0_0j0
  · exact n13130_0_0j1
  · exact n13130_0_0j2
  · exact n13130_0_0j3
  · exact n13130_0_0j4
  · exact n13130_0_0j5
  · exact n13130_0_0j6
  · exact n13130_0_0j7
  · exact n13130_0_0j8
  · exact n13130_0_0j9
  · exact n13130_0_0j10
private theorem n13131_0_0j0 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t0
private theorem n13131_0_0j1 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t1
private theorem n13131_0_0j2 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t2
private theorem n13131_0_0j3 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t3
private theorem n13131_0_0j5 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t5
private theorem n13131_0_0j6 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13131_0_0v (fun _ => activeSpan198) n13131_0_0t6
private theorem n13131_0_0j7 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t7
private theorem n13131_0_0j8 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t8
private theorem n13131_0_0j9 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13131_0_0v (by simp) n13131_0_0t9
private theorem n13131_0_0j4 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13131_valid endpointValue13132_valid endpointPass13131_4
private theorem n13131_0_0j10 : SpanFeatureComponent (atomOwner ⟨13131,by decide⟩) 198 (⟨3255939,3276800,by decide,by decide⟩ : ℚ) (⟨2683,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13131_valid endpointValue13132_valid endpointPass13131_10
theorem atomReplay13131 : Numerics.SpanFeatureBounds (atomOwner ⟨13131,by decide⟩) (atomSpan ⟨13131,by decide⟩) (atomLeft ⟨13131,by decide⟩) (atomRight ⟨13131,by decide⟩) := by
  have hs : atomSpan ⟨13131,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13131,by decide⟩ = (⟨3255939,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13131,by decide⟩ = (⟨2683,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13131_0_0j0
  · exact n13131_0_0j1
  · exact n13131_0_0j2
  · exact n13131_0_0j3
  · exact n13131_0_0j4
  · exact n13131_0_0j5
  · exact n13131_0_0j6
  · exact n13131_0_0j7
  · exact n13131_0_0j8
  · exact n13131_0_0j9
  · exact n13131_0_0j10
private theorem n13132_0_0j0 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t0
private theorem n13132_0_0j1 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t1
private theorem n13132_0_0j2 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t2
private theorem n13132_0_0j3 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t3
private theorem n13132_0_0j5 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t5
private theorem n13132_0_0j6 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13132_0_0v (fun _ => activeSpan198) n13132_0_0t6
private theorem n13132_0_0j7 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t7
private theorem n13132_0_0j8 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t8
private theorem n13132_0_0j9 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13132_0_0v (by simp) n13132_0_0t9
private theorem n13132_0_0j4 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13132_valid endpointValue13133_valid endpointPass13132_4
private theorem n13132_0_0j10 : SpanFeatureComponent (atomOwner ⟨13132,by decide⟩) 198 (⟨2683,2700,by decide,by decide⟩ : ℚ) (⟨87922639,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13132_valid endpointValue13133_valid endpointPass13132_10
theorem atomReplay13132 : Numerics.SpanFeatureBounds (atomOwner ⟨13132,by decide⟩) (atomSpan ⟨13132,by decide⟩) (atomLeft ⟨13132,by decide⟩) (atomRight ⟨13132,by decide⟩) := by
  have hs : atomSpan ⟨13132,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13132,by decide⟩ = (⟨2683,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13132,by decide⟩ = (⟨87922639,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13132_0_0j0
  · exact n13132_0_0j1
  · exact n13132_0_0j2
  · exact n13132_0_0j3
  · exact n13132_0_0j4
  · exact n13132_0_0j5
  · exact n13132_0_0j6
  · exact n13132_0_0j7
  · exact n13132_0_0j8
  · exact n13132_0_0j9
  · exact n13132_0_0j10
private theorem n13133_0_0j0 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t0
private theorem n13133_0_0j1 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t1
private theorem n13133_0_0j2 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t2
private theorem n13133_0_0j3 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t3
private theorem n13133_0_0j5 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t5
private theorem n13133_0_0j6 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13133_0_0v (fun _ => activeSpan198) n13133_0_0t6
private theorem n13133_0_0j7 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t7
private theorem n13133_0_0j8 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t8
private theorem n13133_0_0j9 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13133_0_0v (by simp) n13133_0_0t9
private theorem n13133_0_0j4 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13133_valid endpointValue13134_valid endpointPass13133_4
private theorem n13133_0_0j10 : SpanFeatureComponent (atomOwner ⟨13133,by decide⟩) 198 (⟨87922639,88473600,by decide,by decide⟩ : ℚ) (⟨407077,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13133_valid endpointValue13134_valid endpointPass13133_10
theorem atomReplay13133 : Numerics.SpanFeatureBounds (atomOwner ⟨13133,by decide⟩) (atomSpan ⟨13133,by decide⟩) (atomLeft ⟨13133,by decide⟩) (atomRight ⟨13133,by decide⟩) := by
  have hs : atomSpan ⟨13133,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13133,by decide⟩ = (⟨87922639,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13133,by decide⟩ = (⟨407077,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13133_0_0j0
  · exact n13133_0_0j1
  · exact n13133_0_0j2
  · exact n13133_0_0j3
  · exact n13133_0_0j4
  · exact n13133_0_0j5
  · exact n13133_0_0j6
  · exact n13133_0_0j7
  · exact n13133_0_0j8
  · exact n13133_0_0j9
  · exact n13133_0_0j10
private theorem n13134_0_0j0 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t0
private theorem n13134_0_0j1 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t1
private theorem n13134_0_0j2 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t2
private theorem n13134_0_0j3 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t3
private theorem n13134_0_0j5 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t5
private theorem n13134_0_0j6 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13134_0_0v (fun _ => activeSpan198) n13134_0_0t6
private theorem n13134_0_0j7 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t7
private theorem n13134_0_0j8 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t8
private theorem n13134_0_0j9 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13134_0_0v (by simp) n13134_0_0t9
private theorem n13134_0_0j4 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13134_valid endpointValue13135_valid endpointPass13134_4
private theorem n13134_0_0j10 : SpanFeatureComponent (atomOwner ⟨13134,by decide⟩) 198 (⟨407077,409600,by decide,by decide⟩ : ℚ) (⟨87934517,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13134_valid endpointValue13135_valid endpointPass13134_10
theorem atomReplay13134 : Numerics.SpanFeatureBounds (atomOwner ⟨13134,by decide⟩) (atomSpan ⟨13134,by decide⟩) (atomLeft ⟨13134,by decide⟩) (atomRight ⟨13134,by decide⟩) := by
  have hs : atomSpan ⟨13134,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13134,by decide⟩ = (⟨407077,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13134,by decide⟩ = (⟨87934517,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13134_0_0j0
  · exact n13134_0_0j1
  · exact n13134_0_0j2
  · exact n13134_0_0j3
  · exact n13134_0_0j4
  · exact n13134_0_0j5
  · exact n13134_0_0j6
  · exact n13134_0_0j7
  · exact n13134_0_0j8
  · exact n13134_0_0j9
  · exact n13134_0_0j10
private theorem n13135_0_0j0 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t0
private theorem n13135_0_0j1 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t1
private theorem n13135_0_0j2 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t2
private theorem n13135_0_0j3 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t3
private theorem n13135_0_0j5 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t5
private theorem n13135_0_0j6 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13135_0_0v (fun _ => activeSpan198) n13135_0_0t6
private theorem n13135_0_0j7 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t7
private theorem n13135_0_0j8 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t8
private theorem n13135_0_0j9 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13135_0_0v (by simp) n13135_0_0t9
private theorem n13135_0_0j4 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13135_valid endpointValue13136_valid endpointPass13135_4
private theorem n13135_0_0j10 : SpanFeatureComponent (atomOwner ⟨13135,by decide⟩) 198 (⟨87934517,88473600,by decide,by decide⟩ : ℚ) (⟨1374067,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13135_valid endpointValue13136_valid endpointPass13135_10
theorem atomReplay13135 : Numerics.SpanFeatureBounds (atomOwner ⟨13135,by decide⟩) (atomSpan ⟨13135,by decide⟩) (atomLeft ⟨13135,by decide⟩) (atomRight ⟨13135,by decide⟩) := by
  have hs : atomSpan ⟨13135,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13135,by decide⟩ = (⟨87934517,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13135,by decide⟩ = (⟨1374067,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13135_0_0j0
  · exact n13135_0_0j1
  · exact n13135_0_0j2
  · exact n13135_0_0j3
  · exact n13135_0_0j4
  · exact n13135_0_0j5
  · exact n13135_0_0j6
  · exact n13135_0_0j7
  · exact n13135_0_0j8
  · exact n13135_0_0j9
  · exact n13135_0_0j10
private theorem n13136_0_0j0 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t0
private theorem n13136_0_0j1 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t1
private theorem n13136_0_0j2 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t2
private theorem n13136_0_0j3 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t3
private theorem n13136_0_0j5 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t5
private theorem n13136_0_0j6 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13136_0_0v (fun _ => activeSpan198) n13136_0_0t6
private theorem n13136_0_0j7 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t7
private theorem n13136_0_0j8 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t8
private theorem n13136_0_0j9 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13136_0_0v (by simp) n13136_0_0t9
private theorem n13136_0_0j4 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13136_valid endpointValue13137_valid endpointPass13136_4
private theorem n13136_0_0j10 : SpanFeatureComponent (atomOwner ⟨13136,by decide⟩) 198 (⟨1374067,1382400,by decide,by decide⟩ : ℚ) (⟨3257257,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13136_valid endpointValue13137_valid endpointPass13136_10
theorem atomReplay13136 : Numerics.SpanFeatureBounds (atomOwner ⟨13136,by decide⟩) (atomSpan ⟨13136,by decide⟩) (atomLeft ⟨13136,by decide⟩) (atomRight ⟨13136,by decide⟩) := by
  have hs : atomSpan ⟨13136,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13136,by decide⟩ = (⟨1374067,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13136,by decide⟩ = (⟨3257257,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13136_0_0j0
  · exact n13136_0_0j1
  · exact n13136_0_0j2
  · exact n13136_0_0j3
  · exact n13136_0_0j4
  · exact n13136_0_0j5
  · exact n13136_0_0j6
  · exact n13136_0_0j7
  · exact n13136_0_0j8
  · exact n13136_0_0j9
  · exact n13136_0_0j10
private theorem n13137_0_0j0 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t0
private theorem n13137_0_0j1 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t1
private theorem n13137_0_0j2 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t2
private theorem n13137_0_0j3 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t3
private theorem n13137_0_0j5 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t5
private theorem n13137_0_0j6 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13137_0_0v (fun _ => activeSpan198) n13137_0_0t6
private theorem n13137_0_0j7 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t7
private theorem n13137_0_0j8 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t8
private theorem n13137_0_0j9 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13137_0_0v (by simp) n13137_0_0t9
private theorem n13137_0_0j4 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13137_valid endpointValue13138_valid endpointPass13137_4
private theorem n13137_0_0j10 : SpanFeatureComponent (atomOwner ⟨13137,by decide⟩) 198 (⟨3257257,3276800,by decide,by decide⟩ : ℚ) (⟨10993933,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13137_valid endpointValue13138_valid endpointPass13137_10
theorem atomReplay13137 : Numerics.SpanFeatureBounds (atomOwner ⟨13137,by decide⟩) (atomSpan ⟨13137,by decide⟩) (atomLeft ⟨13137,by decide⟩) (atomRight ⟨13137,by decide⟩) := by
  have hs : atomSpan ⟨13137,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13137,by decide⟩ = (⟨3257257,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13137,by decide⟩ = (⟨10993933,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13137_0_0j0
  · exact n13137_0_0j1
  · exact n13137_0_0j2
  · exact n13137_0_0j3
  · exact n13137_0_0j4
  · exact n13137_0_0j5
  · exact n13137_0_0j6
  · exact n13137_0_0j7
  · exact n13137_0_0j8
  · exact n13137_0_0j9
  · exact n13137_0_0j10
private theorem n13138_0_0j0 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t0
private theorem n13138_0_0j1 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t1
private theorem n13138_0_0j2 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t2
private theorem n13138_0_0j3 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t3
private theorem n13138_0_0j5 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t5
private theorem n13138_0_0j6 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13138_0_0v (fun _ => activeSpan198) n13138_0_0t6
private theorem n13138_0_0j7 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t7
private theorem n13138_0_0j8 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t8
private theorem n13138_0_0j9 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13138_0_0v (by simp) n13138_0_0t9
private theorem n13138_0_0j4 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13138_valid endpointValue13139_valid endpointPass13138_4
private theorem n13138_0_0j10 : SpanFeatureComponent (atomOwner ⟨13138,by decide⟩) 198 (⟨10993933,11059200,by decide,by decide⟩ : ℚ) (⟨87956857,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13138_valid endpointValue13139_valid endpointPass13138_10
theorem atomReplay13138 : Numerics.SpanFeatureBounds (atomOwner ⟨13138,by decide⟩) (atomSpan ⟨13138,by decide⟩) (atomLeft ⟨13138,by decide⟩) (atomRight ⟨13138,by decide⟩) := by
  have hs : atomSpan ⟨13138,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13138,by decide⟩ = (⟨10993933,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13138,by decide⟩ = (⟨87956857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13138_0_0j0
  · exact n13138_0_0j1
  · exact n13138_0_0j2
  · exact n13138_0_0j3
  · exact n13138_0_0j4
  · exact n13138_0_0j5
  · exact n13138_0_0j6
  · exact n13138_0_0j7
  · exact n13138_0_0j8
  · exact n13138_0_0j9
  · exact n13138_0_0j10
private theorem n13139_0_0j0 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t0
private theorem n13139_0_0j1 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t1
private theorem n13139_0_0j2 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t2
private theorem n13139_0_0j3 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t3
private theorem n13139_0_0j5 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t5
private theorem n13139_0_0j6 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13139_0_0v (fun _ => activeSpan198) n13139_0_0t6
private theorem n13139_0_0j7 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t7
private theorem n13139_0_0j8 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t8
private theorem n13139_0_0j9 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13139_0_0v (by simp) n13139_0_0t9
private theorem n13139_0_0j4 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13139_valid endpointValue13140_valid endpointPass13139_4
private theorem n13139_0_0j10 : SpanFeatureComponent (atomOwner ⟨13139,by decide⟩) 198 (⟨87956857,88473600,by decide,by decide⟩ : ℚ) (⟨6363,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13139_valid endpointValue13140_valid endpointPass13139_10
theorem atomReplay13139 : Numerics.SpanFeatureBounds (atomOwner ⟨13139,by decide⟩) (atomSpan ⟨13139,by decide⟩) (atomLeft ⟨13139,by decide⟩) (atomRight ⟨13139,by decide⟩) := by
  have hs : atomSpan ⟨13139,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13139,by decide⟩ = (⟨87956857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13139,by decide⟩ = (⟨6363,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13139_0_0j0
  · exact n13139_0_0j1
  · exact n13139_0_0j2
  · exact n13139_0_0j3
  · exact n13139_0_0j4
  · exact n13139_0_0j5
  · exact n13139_0_0j6
  · exact n13139_0_0j7
  · exact n13139_0_0j8
  · exact n13139_0_0j9
  · exact n13139_0_0j10
private theorem n13140_0_0j0 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t0
private theorem n13140_0_0j1 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t1
private theorem n13140_0_0j2 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t2
private theorem n13140_0_0j3 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t3
private theorem n13140_0_0j5 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t5
private theorem n13140_0_0j6 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13140_0_0v (fun _ => activeSpan198) n13140_0_0t6
private theorem n13140_0_0j7 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t7
private theorem n13140_0_0j8 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t8
private theorem n13140_0_0j9 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13140_0_0v (by simp) n13140_0_0t9
private theorem n13140_0_0j4 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13140_valid endpointValue13141_valid endpointPass13140_4
private theorem n13140_0_0j10 : SpanFeatureComponent (atomOwner ⟨13140,by decide⟩) 198 (⟨6363,6400,by decide,by decide⟩ : ℚ) (⟨87967223,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13140_valid endpointValue13141_valid endpointPass13140_10
theorem atomReplay13140 : Numerics.SpanFeatureBounds (atomOwner ⟨13140,by decide⟩) (atomSpan ⟨13140,by decide⟩) (atomLeft ⟨13140,by decide⟩) (atomRight ⟨13140,by decide⟩) := by
  have hs : atomSpan ⟨13140,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13140,by decide⟩ = (⟨6363,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13140,by decide⟩ = (⟨87967223,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13140_0_0j0
  · exact n13140_0_0j1
  · exact n13140_0_0j2
  · exact n13140_0_0j3
  · exact n13140_0_0j4
  · exact n13140_0_0j5
  · exact n13140_0_0j6
  · exact n13140_0_0j7
  · exact n13140_0_0j8
  · exact n13140_0_0j9
  · exact n13140_0_0j10
private theorem n13141_0_0j0 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t0
private theorem n13141_0_0j1 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t1
private theorem n13141_0_0j2 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t2
private theorem n13141_0_0j3 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t3
private theorem n13141_0_0j5 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t5
private theorem n13141_0_0j6 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13141_0_0v (fun _ => activeSpan198) n13141_0_0t6
private theorem n13141_0_0j7 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t7
private theorem n13141_0_0j8 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t8
private theorem n13141_0_0j9 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13141_0_0v (by simp) n13141_0_0t9
private theorem n13141_0_0j4 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13141_valid endpointValue13142_valid endpointPass13141_4
private theorem n13141_0_0j10 : SpanFeatureComponent (atomOwner ⟨13141,by decide⟩) 198 (⟨87967223,88473600,by decide,by decide⟩ : ℚ) (⟨10996523,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13141_valid endpointValue13142_valid endpointPass13141_10
theorem atomReplay13141 : Numerics.SpanFeatureBounds (atomOwner ⟨13141,by decide⟩) (atomSpan ⟨13141,by decide⟩) (atomLeft ⟨13141,by decide⟩) (atomRight ⟨13141,by decide⟩) := by
  have hs : atomSpan ⟨13141,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13141,by decide⟩ = (⟨87967223,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13141,by decide⟩ = (⟨10996523,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13141_0_0j0
  · exact n13141_0_0j1
  · exact n13141_0_0j2
  · exact n13141_0_0j3
  · exact n13141_0_0j4
  · exact n13141_0_0j5
  · exact n13141_0_0j6
  · exact n13141_0_0j7
  · exact n13141_0_0j8
  · exact n13141_0_0j9
  · exact n13141_0_0j10
private theorem n13142_0_0j0 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t0
private theorem n13142_0_0j1 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t1
private theorem n13142_0_0j2 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t2
private theorem n13142_0_0j3 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t3
private theorem n13142_0_0j5 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t5
private theorem n13142_0_0j6 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13142_0_0v (fun _ => activeSpan198) n13142_0_0t6
private theorem n13142_0_0j7 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t7
private theorem n13142_0_0j8 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t8
private theorem n13142_0_0j9 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13142_0_0v (by simp) n13142_0_0t9
private theorem n13142_0_0j4 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13142_valid endpointValue13143_valid endpointPass13142_4
private theorem n13142_0_0j10 : SpanFeatureComponent (atomOwner ⟨13142,by decide⟩) 198 (⟨10996523,11059200,by decide,by decide⟩ : ℚ) (⟨1374713,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13142_valid endpointValue13143_valid endpointPass13142_10
theorem atomReplay13142 : Numerics.SpanFeatureBounds (atomOwner ⟨13142,by decide⟩) (atomSpan ⟨13142,by decide⟩) (atomLeft ⟨13142,by decide⟩) (atomRight ⟨13142,by decide⟩) := by
  have hs : atomSpan ⟨13142,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13142,by decide⟩ = (⟨10996523,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13142,by decide⟩ = (⟨1374713,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13142_0_0j0
  · exact n13142_0_0j1
  · exact n13142_0_0j2
  · exact n13142_0_0j3
  · exact n13142_0_0j4
  · exact n13142_0_0j5
  · exact n13142_0_0j6
  · exact n13142_0_0j7
  · exact n13142_0_0j8
  · exact n13142_0_0j9
  · exact n13142_0_0j10
private theorem n13143_0_0j0 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t0
private theorem n13143_0_0j1 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t1
private theorem n13143_0_0j2 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t2
private theorem n13143_0_0j3 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t3
private theorem n13143_0_0j5 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t5
private theorem n13143_0_0j6 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13143_0_0v (fun _ => activeSpan198) n13143_0_0t6
private theorem n13143_0_0j7 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t7
private theorem n13143_0_0j8 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t8
private theorem n13143_0_0j9 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13143_0_0v (by simp) n13143_0_0t9
private theorem n13143_0_0j4 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13143_valid endpointValue13144_valid endpointPass13143_4
private theorem n13143_0_0j10 : SpanFeatureComponent (atomOwner ⟨13143,by decide⟩) 198 (⟨1374713,1382400,by decide,by decide⟩ : ℚ) (⟨407363,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13143_valid endpointValue13144_valid endpointPass13143_10
theorem atomReplay13143 : Numerics.SpanFeatureBounds (atomOwner ⟨13143,by decide⟩) (atomSpan ⟨13143,by decide⟩) (atomLeft ⟨13143,by decide⟩) (atomRight ⟨13143,by decide⟩) := by
  have hs : atomSpan ⟨13143,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13143,by decide⟩ = (⟨1374713,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13143,by decide⟩ = (⟨407363,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13143_0_0j0
  · exact n13143_0_0j1
  · exact n13143_0_0j2
  · exact n13143_0_0j3
  · exact n13143_0_0j4
  · exact n13143_0_0j5
  · exact n13143_0_0j6
  · exact n13143_0_0j7
  · exact n13143_0_0j8
  · exact n13143_0_0j9
  · exact n13143_0_0j10
private theorem n13144_0_0j0 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t0
private theorem n13144_0_0j1 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t1
private theorem n13144_0_0j2 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t2
private theorem n13144_0_0j3 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t3
private theorem n13144_0_0j5 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t5
private theorem n13144_0_0j6 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13144_0_0v (fun _ => activeSpan198) n13144_0_0t6
private theorem n13144_0_0j7 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t7
private theorem n13144_0_0j8 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t8
private theorem n13144_0_0j9 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13144_0_0v (by simp) n13144_0_0t9
private theorem n13144_0_0j4 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13144_valid endpointValue13145_valid endpointPass13144_4
private theorem n13144_0_0j10 : SpanFeatureComponent (atomOwner ⟨13144,by decide⟩) 198 (⟨407363,409600,by decide,by decide⟩ : ℚ) (⟨5371,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13144_valid endpointValue13145_valid endpointPass13144_10
theorem atomReplay13144 : Numerics.SpanFeatureBounds (atomOwner ⟨13144,by decide⟩) (atomSpan ⟨13144,by decide⟩) (atomLeft ⟨13144,by decide⟩) (atomRight ⟨13144,by decide⟩) := by
  have hs : atomSpan ⟨13144,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13144,by decide⟩ = (⟨407363,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13144,by decide⟩ = (⟨5371,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13144_0_0j0
  · exact n13144_0_0j1
  · exact n13144_0_0j2
  · exact n13144_0_0j3
  · exact n13144_0_0j4
  · exact n13144_0_0j5
  · exact n13144_0_0j6
  · exact n13144_0_0j7
  · exact n13144_0_0j8
  · exact n13144_0_0j9
  · exact n13144_0_0j10
private theorem n13145_0_0j0 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t0
private theorem n13145_0_0j1 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t1
private theorem n13145_0_0j2 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t2
private theorem n13145_0_0j3 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t3
private theorem n13145_0_0j5 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t5
private theorem n13145_0_0j6 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13145_0_0v (fun _ => activeSpan198) n13145_0_0t6
private theorem n13145_0_0j7 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t7
private theorem n13145_0_0j8 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t8
private theorem n13145_0_0j9 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13145_0_0v (by simp) n13145_0_0t9
private theorem n13145_0_0j4 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13145_valid endpointValue13146_valid endpointPass13145_4
private theorem n13145_0_0j10 : SpanFeatureComponent (atomOwner ⟨13145,by decide⟩) 198 (⟨5371,5400,by decide,by decide⟩ : ℚ) (⟨11000719,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13145_valid endpointValue13146_valid endpointPass13145_10
theorem atomReplay13145 : Numerics.SpanFeatureBounds (atomOwner ⟨13145,by decide⟩) (atomSpan ⟨13145,by decide⟩) (atomLeft ⟨13145,by decide⟩) (atomRight ⟨13145,by decide⟩) := by
  have hs : atomSpan ⟨13145,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13145,by decide⟩ = (⟨5371,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13145,by decide⟩ = (⟨11000719,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13145_0_0j0
  · exact n13145_0_0j1
  · exact n13145_0_0j2
  · exact n13145_0_0j3
  · exact n13145_0_0j4
  · exact n13145_0_0j5
  · exact n13145_0_0j6
  · exact n13145_0_0j7
  · exact n13145_0_0j8
  · exact n13145_0_0j9
  · exact n13145_0_0j10
private theorem n13146_0_0j0 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t0
private theorem n13146_0_0j1 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t1
private theorem n13146_0_0j2 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t2
private theorem n13146_0_0j3 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t3
private theorem n13146_0_0j5 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t5
private theorem n13146_0_0j6 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13146_0_0v (fun _ => activeSpan198) n13146_0_0t6
private theorem n13146_0_0j7 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t7
private theorem n13146_0_0j8 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t8
private theorem n13146_0_0j9 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13146_0_0v (by simp) n13146_0_0t9
private theorem n13146_0_0j4 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13146_valid endpointValue13147_valid endpointPass13146_4
private theorem n13146_0_0j10 : SpanFeatureComponent (atomOwner ⟨13146,by decide⟩) 198 (⟨11000719,11059200,by decide,by decide⟩ : ℚ) (⟨50933,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13146_valid endpointValue13147_valid endpointPass13146_10
theorem atomReplay13146 : Numerics.SpanFeatureBounds (atomOwner ⟨13146,by decide⟩) (atomSpan ⟨13146,by decide⟩) (atomLeft ⟨13146,by decide⟩) (atomRight ⟨13146,by decide⟩) := by
  have hs : atomSpan ⟨13146,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13146,by decide⟩ = (⟨11000719,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13146,by decide⟩ = (⟨50933,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13146_0_0j0
  · exact n13146_0_0j1
  · exact n13146_0_0j2
  · exact n13146_0_0j3
  · exact n13146_0_0j4
  · exact n13146_0_0j5
  · exact n13146_0_0j6
  · exact n13146_0_0j7
  · exact n13146_0_0j8
  · exact n13146_0_0j9
  · exact n13146_0_0j10
private theorem n13147_0_0j0 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t0
private theorem n13147_0_0j1 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t1
private theorem n13147_0_0j2 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t2
private theorem n13147_0_0j3 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t3
private theorem n13147_0_0j5 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t5
private theorem n13147_0_0j6 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13147_0_0v (fun _ => activeSpan198) n13147_0_0t6
private theorem n13147_0_0j7 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t7
private theorem n13147_0_0j8 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t8
private theorem n13147_0_0j9 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13147_0_0v (by simp) n13147_0_0t9
private theorem n13147_0_0j4 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13147_valid endpointValue13148_valid endpointPass13147_4
private theorem n13147_0_0j10 : SpanFeatureComponent (atomOwner ⟨13147,by decide⟩) 198 (⟨50933,51200,by decide,by decide⟩ : ℚ) (⟨171919,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13147_valid endpointValue13148_valid endpointPass13147_10
theorem atomReplay13147 : Numerics.SpanFeatureBounds (atomOwner ⟨13147,by decide⟩) (atomSpan ⟨13147,by decide⟩) (atomLeft ⟨13147,by decide⟩) (atomRight ⟨13147,by decide⟩) := by
  have hs : atomSpan ⟨13147,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13147,by decide⟩ = (⟨50933,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13147,by decide⟩ = (⟨171919,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13147_0_0j0
  · exact n13147_0_0j1
  · exact n13147_0_0j2
  · exact n13147_0_0j3
  · exact n13147_0_0j4
  · exact n13147_0_0j5
  · exact n13147_0_0j6
  · exact n13147_0_0j7
  · exact n13147_0_0j8
  · exact n13147_0_0j9
  · exact n13147_0_0j10
private theorem n13148_0_0j0 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_0_0v (by simp) n13148_0_0t0
private theorem n13148_0_0j1 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_0_0v (by simp) n13148_0_0t1
private theorem n13148_0_0j2 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_0_0v (by simp) n13148_0_0t2
private theorem n13148_0_0j3 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_0_0v (by simp) n13148_0_0t3
private theorem n13148_0_0j6 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13148_0_0v (fun _ => activeSpan198) n13148_0_0t6
private theorem n13148_0_0j7 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_0_0v (by simp) n13148_0_0t7
private theorem n13148_0_0j8 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_0_0v (by simp) n13148_0_0t8
private theorem n13148_0_0j9 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_0_0v (by simp) n13148_0_0t9
private theorem n13148_1_0j5 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨1375453,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_1_0v (by simp) n13148_1_0t5
private theorem n13148_1_1j5 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨1375453,1382400,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13148_1_1v (by simp) n13148_1_1t5
private theorem n13148_0_0j5 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13148_1_0j5 n13148_1_1j5
private theorem n13148_0_0j4 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13148_valid endpointValue13149_valid endpointPass13148_4
private theorem n13148_0_0j10 : SpanFeatureComponent (atomOwner ⟨13148,by decide⟩) 198 (⟨171919,172800,by decide,by decide⟩ : ℚ) (⟨199,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13148_valid endpointValue13149_valid endpointPass13148_10
theorem atomReplay13148 : Numerics.SpanFeatureBounds (atomOwner ⟨13148,by decide⟩) (atomSpan ⟨13148,by decide⟩) (atomLeft ⟨13148,by decide⟩) (atomRight ⟨13148,by decide⟩) := by
  have hs : atomSpan ⟨13148,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13148,by decide⟩ = (⟨171919,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13148,by decide⟩ = (⟨199,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13148_0_0j0
  · exact n13148_0_0j1
  · exact n13148_0_0j2
  · exact n13148_0_0j3
  · exact n13148_0_0j4
  · exact n13148_0_0j5
  · exact n13148_0_0j6
  · exact n13148_0_0j7
  · exact n13148_0_0j8
  · exact n13148_0_0j9
  · exact n13148_0_0j10
private theorem n13149_0_0j0 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t0
private theorem n13149_0_0j1 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t1
private theorem n13149_0_0j2 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t2
private theorem n13149_0_0j3 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t3
private theorem n13149_0_0j5 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t5
private theorem n13149_0_0j6 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13149_0_0v (fun _ => activeSpan199) n13149_0_0t6
private theorem n13149_0_0j7 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t7
private theorem n13149_0_0j8 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t8
private theorem n13149_0_0j9 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13149_0_0v (by simp) n13149_0_0t9
private theorem n13149_0_0j4 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13149_valid endpointValue13150_valid endpointPass13149_4
private theorem n13149_0_0j10 : SpanFeatureComponent (atomOwner ⟨13149,by decide⟩) 199 (⟨199,200,by decide,by decide⟩ : ℚ) (⟨171953,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13149_valid endpointValue13150_valid endpointPass13149_10
theorem atomReplay13149 : Numerics.SpanFeatureBounds (atomOwner ⟨13149,by decide⟩) (atomSpan ⟨13149,by decide⟩) (atomLeft ⟨13149,by decide⟩) (atomRight ⟨13149,by decide⟩) := by
  have hs : atomSpan ⟨13149,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13149,by decide⟩ = (⟨199,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13149,by decide⟩ = (⟨171953,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13149_0_0j0
  · exact n13149_0_0j1
  · exact n13149_0_0j2
  · exact n13149_0_0j3
  · exact n13149_0_0j4
  · exact n13149_0_0j5
  · exact n13149_0_0j6
  · exact n13149_0_0j7
  · exact n13149_0_0j8
  · exact n13149_0_0j9
  · exact n13149_0_0j10
private theorem n13150_0_0j0 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t0
private theorem n13150_0_0j1 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t1
private theorem n13150_0_0j2 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t2
private theorem n13150_0_0j3 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t3
private theorem n13150_0_0j5 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t5
private theorem n13150_0_0j6 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13150_0_0v (fun _ => activeSpan199) n13150_0_0t6
private theorem n13150_0_0j7 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t7
private theorem n13150_0_0j8 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t8
private theorem n13150_0_0j9 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13150_0_0v (by simp) n13150_0_0t9
private theorem n13150_0_0j4 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13150_valid endpointValue13151_valid endpointPass13150_4
private theorem n13150_0_0j10 : SpanFeatureComponent (atomOwner ⟨13150,by decide⟩) 199 (⟨171953,172800,by decide,by decide⟩ : ℚ) (⟨10191,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13150_valid endpointValue13151_valid endpointPass13150_10
theorem atomReplay13150 : Numerics.SpanFeatureBounds (atomOwner ⟨13150,by decide⟩) (atomSpan ⟨13150,by decide⟩) (atomLeft ⟨13150,by decide⟩) (atomRight ⟨13150,by decide⟩) := by
  have hs : atomSpan ⟨13150,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13150,by decide⟩ = (⟨171953,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13150,by decide⟩ = (⟨10191,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13150_0_0j0
  · exact n13150_0_0j1
  · exact n13150_0_0j2
  · exact n13150_0_0j3
  · exact n13150_0_0j4
  · exact n13150_0_0j5
  · exact n13150_0_0j6
  · exact n13150_0_0j7
  · exact n13150_0_0j8
  · exact n13150_0_0j9
  · exact n13150_0_0j10
private theorem n13151_0_0j0 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t0
private theorem n13151_0_0j1 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t1
private theorem n13151_0_0j2 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t2
private theorem n13151_0_0j3 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t3
private theorem n13151_0_0j5 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t5
private theorem n13151_0_0j6 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13151_0_0v (fun _ => activeSpan199) n13151_0_0t6
private theorem n13151_0_0j7 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t7
private theorem n13151_0_0j8 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t8
private theorem n13151_0_0j9 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13151_0_0v (by simp) n13151_0_0t9
private theorem n13151_0_0j4 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13151_valid endpointValue13152_valid endpointPass13151_4
private theorem n13151_0_0j10 : SpanFeatureComponent (atomOwner ⟨13151,by decide⟩) 199 (⟨10191,10240,by decide,by decide⟩ : ℚ) (⟨215,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13151_valid endpointValue13152_valid endpointPass13151_10
theorem atomReplay13151 : Numerics.SpanFeatureBounds (atomOwner ⟨13151,by decide⟩) (atomSpan ⟨13151,by decide⟩) (atomLeft ⟨13151,by decide⟩) (atomRight ⟨13151,by decide⟩) := by
  have hs : atomSpan ⟨13151,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13151,by decide⟩ = (⟨10191,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13151,by decide⟩ = (⟨215,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13151_0_0j0
  · exact n13151_0_0j1
  · exact n13151_0_0j2
  · exact n13151_0_0j3
  · exact n13151_0_0j4
  · exact n13151_0_0j5
  · exact n13151_0_0j6
  · exact n13151_0_0j7
  · exact n13151_0_0j8
  · exact n13151_0_0j9
  · exact n13151_0_0j10

theorem replayPart410 : CoversIndices AtomReplayed 13120 13152 := by
  refine coversIndices_of_fin (P := AtomReplayed) 13120 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay13120
  · intro h
    exact atomReplay13121
  · intro h
    exact atomReplay13122
  · intro h
    exact atomReplay13123
  · intro h
    exact atomReplay13124
  · intro h
    exact atomReplay13125
  · intro h
    exact atomReplay13126
  · intro h
    exact atomReplay13127
  · intro h
    exact atomReplay13128
  · intro h
    exact atomReplay13129
  · intro h
    exact atomReplay13130
  · intro h
    exact atomReplay13131
  · intro h
    exact atomReplay13132
  · intro h
    exact atomReplay13133
  · intro h
    exact atomReplay13134
  · intro h
    exact atomReplay13135
  · intro h
    exact atomReplay13136
  · intro h
    exact atomReplay13137
  · intro h
    exact atomReplay13138
  · intro h
    exact atomReplay13139
  · intro h
    exact atomReplay13140
  · intro h
    exact atomReplay13141
  · intro h
    exact atomReplay13142
  · intro h
    exact atomReplay13143
  · intro h
    exact atomReplay13144
  · intro h
    exact atomReplay13145
  · intro h
    exact atomReplay13146
  · intro h
    exact atomReplay13147
  · intro h
    exact atomReplay13148
  · intro h
    exact atomReplay13149
  · intro h
    exact atomReplay13150
  · intro h
    exact atomReplay13151
end Frankl.CertificateFeature
