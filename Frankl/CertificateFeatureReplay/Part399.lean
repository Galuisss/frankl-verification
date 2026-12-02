import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part399
import Frankl.CertificateFeatureReplay.Part397
import Frankl.CertificateActiveSets.Part035
import Frankl.CertificateActiveSets.Part036
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
import Frankl.CertificateDerivativeRegions.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12768_0_0j0 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t0
private theorem n12768_0_0j1 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t1
private theorem n12768_0_0j2 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t2
private theorem n12768_0_0j3 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t3
private theorem n12768_0_0j5 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t5
private theorem n12768_0_0j6 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12768_0_0v (fun _ => activeSpan143) n12768_0_0t6
private theorem n12768_0_0j7 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t7
private theorem n12768_0_0j8 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t8
private theorem n12768_0_0j9 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12768_0_0v (by simp) n12768_0_0t9
private theorem n12768_0_0j4 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12768_valid endpointValue12769_valid endpointPass12768_4
private theorem n12768_0_0j10 : SpanFeatureComponent (atomOwner ⟨12768,by decide⟩) 143 (⟨508903111,707788800,by decide,by decide⟩ : ℚ) (⟨2356137,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12768_valid endpointValue12769_valid endpointPass12768_10
theorem atomReplay12768 : Numerics.SpanFeatureBounds (atomOwner ⟨12768,by decide⟩) (atomSpan ⟨12768,by decide⟩) (atomLeft ⟨12768,by decide⟩) (atomRight ⟨12768,by decide⟩) := by
  have hs : atomSpan ⟨12768,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12768,by decide⟩ = (⟨508903111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12768,by decide⟩ = (⟨2356137,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12768_0_0j0
  · exact n12768_0_0j1
  · exact n12768_0_0j2
  · exact n12768_0_0j3
  · exact n12768_0_0j4
  · exact n12768_0_0j5
  · exact n12768_0_0j6
  · exact n12768_0_0j7
  · exact n12768_0_0j8
  · exact n12768_0_0j9
  · exact n12768_0_0j10
private theorem n12769_0_0j0 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t0
private theorem n12769_0_0j1 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t1
private theorem n12769_0_0j2 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t2
private theorem n12769_0_0j3 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t3
private theorem n12769_0_0j5 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t5
private theorem n12769_0_0j6 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12769_0_0v (fun _ => activeSpan143) n12769_0_0t6
private theorem n12769_0_0j7 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t7
private theorem n12769_0_0j8 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t8
private theorem n12769_0_0j9 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12769_0_0v (by simp) n12769_0_0t9
private theorem n12769_0_0j4 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12769_valid endpointValue12770_valid endpointPass12769_4
private theorem n12769_0_0j10 : SpanFeatureComponent (atomOwner ⟨12769,by decide⟩) 143 (⟨2356137,3276800,by decide,by decide⟩ : ℚ) (⟨508947821,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12769_valid endpointValue12770_valid endpointPass12769_10
theorem atomReplay12769 : Numerics.SpanFeatureBounds (atomOwner ⟨12769,by decide⟩) (atomSpan ⟨12769,by decide⟩) (atomLeft ⟨12769,by decide⟩) (atomRight ⟨12769,by decide⟩) := by
  have hs : atomSpan ⟨12769,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12769,by decide⟩ = (⟨2356137,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12769,by decide⟩ = (⟨508947821,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12769_0_0j0
  · exact n12769_0_0j1
  · exact n12769_0_0j2
  · exact n12769_0_0j3
  · exact n12769_0_0j4
  · exact n12769_0_0j5
  · exact n12769_0_0j6
  · exact n12769_0_0j7
  · exact n12769_0_0j8
  · exact n12769_0_0j9
  · exact n12769_0_0j10
private theorem n12770_0_0j0 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t0
private theorem n12770_0_0j1 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t1
private theorem n12770_0_0j2 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t2
private theorem n12770_0_0j3 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t3
private theorem n12770_0_0j5 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t5
private theorem n12770_0_0j6 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12770_0_0v (fun _ => activeSpan143) n12770_0_0t6
private theorem n12770_0_0j7 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t7
private theorem n12770_0_0j8 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t8
private theorem n12770_0_0j9 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12770_0_0v (by simp) n12770_0_0t9
private theorem n12770_0_0j4 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12770_valid endpointValue12771_valid endpointPass12770_4
private theorem n12770_0_0j10 : SpanFeatureComponent (atomOwner ⟨12770,by decide⟩) 143 (⟨508947821,707788800,by decide,by decide⟩ : ℚ) (⟨7952653,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12770_valid endpointValue12771_valid endpointPass12770_10
theorem atomReplay12770 : Numerics.SpanFeatureBounds (atomOwner ⟨12770,by decide⟩) (atomSpan ⟨12770,by decide⟩) (atomLeft ⟨12770,by decide⟩) (atomRight ⟨12770,by decide⟩) := by
  have hs : atomSpan ⟨12770,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12770,by decide⟩ = (⟨508947821,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12770,by decide⟩ = (⟨7952653,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12770_0_0j0
  · exact n12770_0_0j1
  · exact n12770_0_0j2
  · exact n12770_0_0j3
  · exact n12770_0_0j4
  · exact n12770_0_0j5
  · exact n12770_0_0j6
  · exact n12770_0_0j7
  · exact n12770_0_0j8
  · exact n12770_0_0j9
  · exact n12770_0_0j10
private theorem n12771_0_0j0 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t0
private theorem n12771_0_0j1 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t1
private theorem n12771_0_0j2 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t2
private theorem n12771_0_0j3 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t3
private theorem n12771_0_0j5 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t5
private theorem n12771_0_0j6 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12771_0_0v (fun _ => activeSpan143) n12771_0_0t6
private theorem n12771_0_0j7 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t7
private theorem n12771_0_0j8 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t8
private theorem n12771_0_0j9 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12771_0_0v (by simp) n12771_0_0t9
private theorem n12771_0_0j4 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12771_valid endpointValue12772_valid endpointPass12771_4
private theorem n12771_0_0j10 : SpanFeatureComponent (atomOwner ⟨12771,by decide⟩) 143 (⟨7952653,11059200,by decide,by decide⟩ : ℚ) (⟨18851537,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12771_valid endpointValue12772_valid endpointPass12771_10
theorem atomReplay12771 : Numerics.SpanFeatureBounds (atomOwner ⟨12771,by decide⟩) (atomSpan ⟨12771,by decide⟩) (atomLeft ⟨12771,by decide⟩) (atomRight ⟨12771,by decide⟩) := by
  have hs : atomSpan ⟨12771,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12771,by decide⟩ = (⟨7952653,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12771,by decide⟩ = (⟨18851537,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12771_0_0j0
  · exact n12771_0_0j1
  · exact n12771_0_0j2
  · exact n12771_0_0j3
  · exact n12771_0_0j4
  · exact n12771_0_0j5
  · exact n12771_0_0j6
  · exact n12771_0_0j7
  · exact n12771_0_0j8
  · exact n12771_0_0j9
  · exact n12771_0_0j10
private theorem n12772_0_0j0 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t0
private theorem n12772_0_0j1 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t1
private theorem n12772_0_0j2 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t2
private theorem n12772_0_0j3 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t3
private theorem n12772_0_0j5 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t5
private theorem n12772_0_0j6 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12772_0_0v (fun _ => activeSpan143) n12772_0_0t6
private theorem n12772_0_0j7 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t7
private theorem n12772_0_0j8 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t8
private theorem n12772_0_0j9 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12772_0_0v (by simp) n12772_0_0t9
private theorem n12772_0_0j4 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12772_valid endpointValue12773_valid endpointPass12772_4
private theorem n12772_0_0j10 : SpanFeatureComponent (atomOwner ⟨12772,by decide⟩) 143 (⟨18851537,26214400,by decide,by decide⟩ : ℚ) (⟨63626617,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12772_valid endpointValue12773_valid endpointPass12772_10
theorem atomReplay12772 : Numerics.SpanFeatureBounds (atomOwner ⟨12772,by decide⟩) (atomSpan ⟨12772,by decide⟩) (atomLeft ⟨12772,by decide⟩) (atomRight ⟨12772,by decide⟩) := by
  have hs : atomSpan ⟨12772,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12772,by decide⟩ = (⟨18851537,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12772,by decide⟩ = (⟨63626617,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12772_0_0j0
  · exact n12772_0_0j1
  · exact n12772_0_0j2
  · exact n12772_0_0j3
  · exact n12772_0_0j4
  · exact n12772_0_0j5
  · exact n12772_0_0j6
  · exact n12772_0_0j7
  · exact n12772_0_0j8
  · exact n12772_0_0j9
  · exact n12772_0_0j10
private theorem n12773_0_0j0 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t0
private theorem n12773_0_0j1 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t1
private theorem n12773_0_0j2 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t2
private theorem n12773_0_0j3 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t3
private theorem n12773_0_0j5 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t5
private theorem n12773_0_0j6 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12773_0_0v (fun _ => activeSpan143) n12773_0_0t6
private theorem n12773_0_0j7 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t7
private theorem n12773_0_0j8 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t8
private theorem n12773_0_0j9 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12773_0_0v (by simp) n12773_0_0t9
private theorem n12773_0_0j4 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12773_valid endpointValue12774_valid endpointPass12773_4
private theorem n12773_0_0j10 : SpanFeatureComponent (atomOwner ⟨12773,by decide⟩) 143 (⟨63626617,88473600,by decide,by decide⟩ : ℚ) (⟨509034097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12773_valid endpointValue12774_valid endpointPass12773_10
theorem atomReplay12773 : Numerics.SpanFeatureBounds (atomOwner ⟨12773,by decide⟩) (atomSpan ⟨12773,by decide⟩) (atomLeft ⟨12773,by decide⟩) (atomRight ⟨12773,by decide⟩) := by
  have hs : atomSpan ⟨12773,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12773,by decide⟩ = (⟨63626617,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12773,by decide⟩ = (⟨509034097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12773_0_0j0
  · exact n12773_0_0j1
  · exact n12773_0_0j2
  · exact n12773_0_0j3
  · exact n12773_0_0j4
  · exact n12773_0_0j5
  · exact n12773_0_0j6
  · exact n12773_0_0j7
  · exact n12773_0_0j8
  · exact n12773_0_0j9
  · exact n12773_0_0j10
private theorem n12774_0_0j0 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t0
private theorem n12774_0_0j1 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t1
private theorem n12774_0_0j2 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t2
private theorem n12774_0_0j3 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t3
private theorem n12774_0_0j5 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t5
private theorem n12774_0_0j6 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12774_0_0v (fun _ => activeSpan143) n12774_0_0t6
private theorem n12774_0_0j7 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t7
private theorem n12774_0_0j8 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t8
private theorem n12774_0_0j9 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12774_0_0v (by simp) n12774_0_0t9
private theorem n12774_0_0j4 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12774_valid endpointValue12775_valid endpointPass12774_4
private theorem n12774_0_0j10 : SpanFeatureComponent (atomOwner ⟨12774,by decide⟩) 143 (⟨509034097,707788800,by decide,by decide⟩ : ℚ) (⟨4603,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12774_valid endpointValue12775_valid endpointPass12774_10
theorem atomReplay12774 : Numerics.SpanFeatureBounds (atomOwner ⟨12774,by decide⟩) (atomSpan ⟨12774,by decide⟩) (atomLeft ⟨12774,by decide⟩) (atomRight ⟨12774,by decide⟩) := by
  have hs : atomSpan ⟨12774,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12774,by decide⟩ = (⟨509034097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12774,by decide⟩ = (⟨4603,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12774_0_0j0
  · exact n12774_0_0j1
  · exact n12774_0_0j2
  · exact n12774_0_0j3
  · exact n12774_0_0j4
  · exact n12774_0_0j5
  · exact n12774_0_0j6
  · exact n12774_0_0j7
  · exact n12774_0_0j8
  · exact n12774_0_0j9
  · exact n12774_0_0j10
private theorem n12775_0_0j0 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t0
private theorem n12775_0_0j1 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t1
private theorem n12775_0_0j2 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t2
private theorem n12775_0_0j3 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t3
private theorem n12775_0_0j5 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t5
private theorem n12775_0_0j6 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12775_0_0v (fun _ => activeSpan143) n12775_0_0t6
private theorem n12775_0_0j7 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t7
private theorem n12775_0_0j8 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t8
private theorem n12775_0_0j9 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12775_0_0v (by simp) n12775_0_0t9
private theorem n12775_0_0j4 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12775_valid endpointValue12776_valid endpointPass12775_4
private theorem n12775_0_0j10 : SpanFeatureComponent (atomOwner ⟨12775,by decide⟩) 143 (⟨4603,6400,by decide,by decide⟩ : ℚ) (⟨509075567,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12775_valid endpointValue12776_valid endpointPass12775_10
theorem atomReplay12775 : Numerics.SpanFeatureBounds (atomOwner ⟨12775,by decide⟩) (atomSpan ⟨12775,by decide⟩) (atomLeft ⟨12775,by decide⟩) (atomRight ⟨12775,by decide⟩) := by
  have hs : atomSpan ⟨12775,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12775,by decide⟩ = (⟨4603,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12775,by decide⟩ = (⟨509075567,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12775_0_0j0
  · exact n12775_0_0j1
  · exact n12775_0_0j2
  · exact n12775_0_0j3
  · exact n12775_0_0j4
  · exact n12775_0_0j5
  · exact n12775_0_0j6
  · exact n12775_0_0j7
  · exact n12775_0_0j8
  · exact n12775_0_0j9
  · exact n12775_0_0j10
private theorem n12776_0_0j0 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t0
private theorem n12776_0_0j1 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t1
private theorem n12776_0_0j2 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t2
private theorem n12776_0_0j3 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t3
private theorem n12776_0_0j5 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t5
private theorem n12776_0_0j6 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12776_0_0v (fun _ => activeSpan143) n12776_0_0t6
private theorem n12776_0_0j7 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t7
private theorem n12776_0_0j8 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t8
private theorem n12776_0_0j9 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12776_0_0v (by simp) n12776_0_0t9
private theorem n12776_0_0j4 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12776_valid endpointValue12777_valid endpointPass12776_4
private theorem n12776_0_0j10 : SpanFeatureComponent (atomOwner ⟨12776,by decide⟩) 143 (⟨509075567,707788800,by decide,by decide⟩ : ℚ) (⟨63636983,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12776_valid endpointValue12777_valid endpointPass12776_10
theorem atomReplay12776 : Numerics.SpanFeatureBounds (atomOwner ⟨12776,by decide⟩) (atomSpan ⟨12776,by decide⟩) (atomLeft ⟨12776,by decide⟩) (atomRight ⟨12776,by decide⟩) := by
  have hs : atomSpan ⟨12776,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12776,by decide⟩ = (⟨509075567,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12776,by decide⟩ = (⟨63636983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12776_0_0j0
  · exact n12776_0_0j1
  · exact n12776_0_0j2
  · exact n12776_0_0j3
  · exact n12776_0_0j4
  · exact n12776_0_0j5
  · exact n12776_0_0j6
  · exact n12776_0_0j7
  · exact n12776_0_0j8
  · exact n12776_0_0j9
  · exact n12776_0_0j10
private theorem n12777_0_0j0 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t0
private theorem n12777_0_0j1 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t1
private theorem n12777_0_0j2 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t2
private theorem n12777_0_0j3 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t3
private theorem n12777_0_0j5 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t5
private theorem n12777_0_0j6 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12777_0_0v (fun _ => activeSpan143) n12777_0_0t6
private theorem n12777_0_0j7 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t7
private theorem n12777_0_0j8 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t8
private theorem n12777_0_0j9 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12777_0_0v (by simp) n12777_0_0t9
private theorem n12777_0_0j4 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12777_valid endpointValue12778_valid endpointPass12777_4
private theorem n12777_0_0j10 : SpanFeatureComponent (atomOwner ⟨12777,by decide⟩) 143 (⟨63636983,88473600,by decide,by decide⟩ : ℚ) (⟨18856143,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12777_valid endpointValue12778_valid endpointPass12777_10
theorem atomReplay12777 : Numerics.SpanFeatureBounds (atomOwner ⟨12777,by decide⟩) (atomSpan ⟨12777,by decide⟩) (atomLeft ⟨12777,by decide⟩) (atomRight ⟨12777,by decide⟩) := by
  have hs : atomSpan ⟨12777,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12777,by decide⟩ = (⟨63636983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12777,by decide⟩ = (⟨18856143,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12777_0_0j0
  · exact n12777_0_0j1
  · exact n12777_0_0j2
  · exact n12777_0_0j3
  · exact n12777_0_0j4
  · exact n12777_0_0j5
  · exact n12777_0_0j6
  · exact n12777_0_0j7
  · exact n12777_0_0j8
  · exact n12777_0_0j9
  · exact n12777_0_0j10
private theorem n12778_0_0j0 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t0
private theorem n12778_0_0j1 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t1
private theorem n12778_0_0j2 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t2
private theorem n12778_0_0j3 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t3
private theorem n12778_0_0j5 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t5
private theorem n12778_0_0j6 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12778_0_0v (fun _ => activeSpan143) n12778_0_0t6
private theorem n12778_0_0j7 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t7
private theorem n12778_0_0j8 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t8
private theorem n12778_0_0j9 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12778_0_0v (by simp) n12778_0_0t9
private theorem n12778_0_0j4 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12778_valid endpointValue12779_valid endpointPass12778_4
private theorem n12778_0_0j10 : SpanFeatureComponent (atomOwner ⟨12778,by decide⟩) 143 (⟨18856143,26214400,by decide,by decide⟩ : ℚ) (⟨7955243,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12778_valid endpointValue12779_valid endpointPass12778_10
theorem atomReplay12778 : Numerics.SpanFeatureBounds (atomOwner ⟨12778,by decide⟩) (atomSpan ⟨12778,by decide⟩) (atomLeft ⟨12778,by decide⟩) (atomRight ⟨12778,by decide⟩) := by
  have hs : atomSpan ⟨12778,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12778,by decide⟩ = (⟨18856143,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12778,by decide⟩ = (⟨7955243,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12778_0_0j0
  · exact n12778_0_0j1
  · exact n12778_0_0j2
  · exact n12778_0_0j3
  · exact n12778_0_0j4
  · exact n12778_0_0j5
  · exact n12778_0_0j6
  · exact n12778_0_0j7
  · exact n12778_0_0j8
  · exact n12778_0_0j9
  · exact n12778_0_0j10
private theorem n12779_0_0j0 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t0
private theorem n12779_0_0j1 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t1
private theorem n12779_0_0j2 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t2
private theorem n12779_0_0j3 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t3
private theorem n12779_0_0j5 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t5
private theorem n12779_0_0j6 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12779_0_0v (fun _ => activeSpan143) n12779_0_0t6
private theorem n12779_0_0j7 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t7
private theorem n12779_0_0j8 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t8
private theorem n12779_0_0j9 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12779_0_0v (by simp) n12779_0_0t9
private theorem n12779_0_0j4 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12779_valid endpointValue12780_valid endpointPass12779_4
private theorem n12779_0_0j10 : SpanFeatureComponent (atomOwner ⟨12779,by decide⟩) 143 (⟨7955243,11059200,by decide,by decide⟩ : ℚ) (⟨509154931,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12779_valid endpointValue12780_valid endpointPass12779_10
theorem atomReplay12779 : Numerics.SpanFeatureBounds (atomOwner ⟨12779,by decide⟩) (atomSpan ⟨12779,by decide⟩) (atomLeft ⟨12779,by decide⟩) (atomRight ⟨12779,by decide⟩) := by
  have hs : atomSpan ⟨12779,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12779,by decide⟩ = (⟨7955243,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12779,by decide⟩ = (⟨509154931,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12779_0_0j0
  · exact n12779_0_0j1
  · exact n12779_0_0j2
  · exact n12779_0_0j3
  · exact n12779_0_0j4
  · exact n12779_0_0j5
  · exact n12779_0_0j6
  · exact n12779_0_0j7
  · exact n12779_0_0j8
  · exact n12779_0_0j9
  · exact n12779_0_0j10
private theorem n12780_0_0j0 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t0
private theorem n12780_0_0j1 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t1
private theorem n12780_0_0j2 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t2
private theorem n12780_0_0j3 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t3
private theorem n12780_0_0j5 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t5
private theorem n12780_0_0j6 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12780_0_0v (fun _ => activeSpan143) n12780_0_0t6
private theorem n12780_0_0j7 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t7
private theorem n12780_0_0j8 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t8
private theorem n12780_0_0j9 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12780_0_0v (by simp) n12780_0_0t9
private theorem n12780_0_0j4 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12780_valid endpointValue12781_valid endpointPass12780_4
private theorem n12780_0_0j10 : SpanFeatureComponent (atomOwner ⟨12780,by decide⟩) 143 (⟨509154931,707788800,by decide,by decide⟩ : ℚ) (⟨2357287,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12780_valid endpointValue12781_valid endpointPass12780_10
theorem atomReplay12780 : Numerics.SpanFeatureBounds (atomOwner ⟨12780,by decide⟩) (atomSpan ⟨12780,by decide⟩) (atomLeft ⟨12780,by decide⟩) (atomRight ⟨12780,by decide⟩) := by
  have hs : atomSpan ⟨12780,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12780,by decide⟩ = (⟨509154931,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12780,by decide⟩ = (⟨2357287,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12780_0_0j0
  · exact n12780_0_0j1
  · exact n12780_0_0j2
  · exact n12780_0_0j3
  · exact n12780_0_0j4
  · exact n12780_0_0j5
  · exact n12780_0_0j6
  · exact n12780_0_0j7
  · exact n12780_0_0j8
  · exact n12780_0_0j9
  · exact n12780_0_0j10
private theorem n12781_0_0j0 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t0
private theorem n12781_0_0j1 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t1
private theorem n12781_0_0j2 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t2
private theorem n12781_0_0j3 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t3
private theorem n12781_0_0j5 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t5
private theorem n12781_0_0j6 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12781_0_0v (fun _ => activeSpan143) n12781_0_0t6
private theorem n12781_0_0j7 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t7
private theorem n12781_0_0j8 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t8
private theorem n12781_0_0j9 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12781_0_0v (by simp) n12781_0_0t9
private theorem n12781_0_0j4 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12781_valid endpointValue12782_valid endpointPass12781_4
private theorem n12781_0_0j10 : SpanFeatureComponent (atomOwner ⟨12781,by decide⟩) 143 (⟨2357287,3276800,by decide,by decide⟩ : ℚ) (⟨509192729,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12781_valid endpointValue12782_valid endpointPass12781_10
theorem atomReplay12781 : Numerics.SpanFeatureBounds (atomOwner ⟨12781,by decide⟩) (atomSpan ⟨12781,by decide⟩) (atomLeft ⟨12781,by decide⟩) (atomRight ⟨12781,by decide⟩) := by
  have hs : atomSpan ⟨12781,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12781,by decide⟩ = (⟨2357287,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12781,by decide⟩ = (⟨509192729,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12781_0_0j0
  · exact n12781_0_0j1
  · exact n12781_0_0j2
  · exact n12781_0_0j3
  · exact n12781_0_0j4
  · exact n12781_0_0j5
  · exact n12781_0_0j6
  · exact n12781_0_0j7
  · exact n12781_0_0j8
  · exact n12781_0_0j9
  · exact n12781_0_0j10
private theorem n12782_0_0j0 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t0
private theorem n12782_0_0j1 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t1
private theorem n12782_0_0j2 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t2
private theorem n12782_0_0j3 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t3
private theorem n12782_0_0j5 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t5
private theorem n12782_0_0j6 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12782_0_0v (fun _ => activeSpan143) n12782_0_0t6
private theorem n12782_0_0j7 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t7
private theorem n12782_0_0j8 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t8
private theorem n12782_0_0j9 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12782_0_0v (by simp) n12782_0_0t9
private theorem n12782_0_0j4 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12782_valid endpointValue12783_valid endpointPass12782_4
private theorem n12782_0_0j10 : SpanFeatureComponent (atomOwner ⟨12782,by decide⟩) 143 (⟨509192729,707788800,by decide,by decide⟩ : ℚ) (⟨994553,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12782_valid endpointValue12783_valid endpointPass12782_10
theorem atomReplay12782 : Numerics.SpanFeatureBounds (atomOwner ⟨12782,by decide⟩) (atomSpan ⟨12782,by decide⟩) (atomLeft ⟨12782,by decide⟩) (atomRight ⟨12782,by decide⟩) := by
  have hs : atomSpan ⟨12782,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12782,by decide⟩ = (⟨509192729,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12782,by decide⟩ = (⟨994553,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12782_0_0j0
  · exact n12782_0_0j1
  · exact n12782_0_0j2
  · exact n12782_0_0j3
  · exact n12782_0_0j4
  · exact n12782_0_0j5
  · exact n12782_0_0j6
  · exact n12782_0_0j7
  · exact n12782_0_0j8
  · exact n12782_0_0j9
  · exact n12782_0_0j10
private theorem n12783_0_0j0 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t0
private theorem n12783_0_0j1 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t1
private theorem n12783_0_0j2 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t2
private theorem n12783_0_0j3 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t3
private theorem n12783_0_0j5 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t5
private theorem n12783_0_0j6 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12783_0_0v (fun _ => activeSpan143) n12783_0_0t6
private theorem n12783_0_0j7 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t7
private theorem n12783_0_0j8 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t8
private theorem n12783_0_0j9 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12783_0_0v (by simp) n12783_0_0t9
private theorem n12783_0_0j4 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12783_valid endpointValue12784_valid endpointPass12783_4
private theorem n12783_0_0j10 : SpanFeatureComponent (atomOwner ⟨12783,by decide⟩) 143 (⟨994553,1382400,by decide,by decide⟩ : ℚ) (⟨18860341,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12783_valid endpointValue12784_valid endpointPass12783_10
theorem atomReplay12783 : Numerics.SpanFeatureBounds (atomOwner ⟨12783,by decide⟩) (atomSpan ⟨12783,by decide⟩) (atomLeft ⟨12783,by decide⟩) (atomRight ⟨12783,by decide⟩) := by
  have hs : atomSpan ⟨12783,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12783,by decide⟩ = (⟨994553,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12783,by decide⟩ = (⟨18860341,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12783_0_0j0
  · exact n12783_0_0j1
  · exact n12783_0_0j2
  · exact n12783_0_0j3
  · exact n12783_0_0j4
  · exact n12783_0_0j5
  · exact n12783_0_0j6
  · exact n12783_0_0j7
  · exact n12783_0_0j8
  · exact n12783_0_0j9
  · exact n12783_0_0j10
private theorem n12784_0_0j0 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t0
private theorem n12784_0_0j1 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t1
private theorem n12784_0_0j2 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t2
private theorem n12784_0_0j3 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t3
private theorem n12784_0_0j5 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t5
private theorem n12784_0_0j6 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12784_0_0v (fun _ => activeSpan143) n12784_0_0t6
private theorem n12784_0_0j7 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t7
private theorem n12784_0_0j8 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t8
private theorem n12784_0_0j9 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12784_0_0v (by simp) n12784_0_0t9
private theorem n12784_0_0j4 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12784_valid endpointValue12785_valid endpointPass12784_4
private theorem n12784_0_0j10 : SpanFeatureComponent (atomOwner ⟨12784,by decide⟩) 143 (⟨18860341,26214400,by decide,by decide⟩ : ℚ) (⟨63655867,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12784_valid endpointValue12785_valid endpointPass12784_10
theorem atomReplay12784 : Numerics.SpanFeatureBounds (atomOwner ⟨12784,by decide⟩) (atomSpan ⟨12784,by decide⟩) (atomLeft ⟨12784,by decide⟩) (atomRight ⟨12784,by decide⟩) := by
  have hs : atomSpan ⟨12784,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12784,by decide⟩ = (⟨18860341,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12784,by decide⟩ = (⟨63655867,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12784_0_0j0
  · exact n12784_0_0j1
  · exact n12784_0_0j2
  · exact n12784_0_0j3
  · exact n12784_0_0j4
  · exact n12784_0_0j5
  · exact n12784_0_0j6
  · exact n12784_0_0j7
  · exact n12784_0_0j8
  · exact n12784_0_0j9
  · exact n12784_0_0j10
private theorem n12785_0_0j0 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t0
private theorem n12785_0_0j1 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t1
private theorem n12785_0_0j2 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t2
private theorem n12785_0_0j3 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t3
private theorem n12785_0_0j5 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t5
private theorem n12785_0_0j6 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12785_0_0v (fun _ => activeSpan143) n12785_0_0t6
private theorem n12785_0_0j7 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t7
private theorem n12785_0_0j8 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t8
private theorem n12785_0_0j9 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12785_0_0v (by simp) n12785_0_0t9
private theorem n12785_0_0j4 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12785_valid endpointValue12786_valid endpointPass12785_4
private theorem n12785_0_0j10 : SpanFeatureComponent (atomOwner ⟨12785,by decide⟩) 143 (⟨63655867,88473600,by decide,by decide⟩ : ℚ) (⟨294723,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12785_valid endpointValue12786_valid endpointPass12785_10
theorem atomReplay12785 : Numerics.SpanFeatureBounds (atomOwner ⟨12785,by decide⟩) (atomSpan ⟨12785,by decide⟩) (atomLeft ⟨12785,by decide⟩) (atomRight ⟨12785,by decide⟩) := by
  have hs : atomSpan ⟨12785,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12785,by decide⟩ = (⟨63655867,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12785,by decide⟩ = (⟨294723,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12785_0_0j0
  · exact n12785_0_0j1
  · exact n12785_0_0j2
  · exact n12785_0_0j3
  · exact n12785_0_0j4
  · exact n12785_0_0j5
  · exact n12785_0_0j6
  · exact n12785_0_0j7
  · exact n12785_0_0j8
  · exact n12785_0_0j9
  · exact n12785_0_0j10
private theorem n12786_0_0j0 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t0
private theorem n12786_0_0j1 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t1
private theorem n12786_0_0j2 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t2
private theorem n12786_0_0j3 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t3
private theorem n12786_0_0j5 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t5
private theorem n12786_0_0j6 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12786_0_0v (fun _ => activeSpan143) n12786_0_0t6
private theorem n12786_0_0j7 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t7
private theorem n12786_0_0j8 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t8
private theorem n12786_0_0j9 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12786_0_0v (by simp) n12786_0_0t9
private theorem n12786_0_0j4 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12786_valid endpointValue12787_valid endpointPass12786_4
private theorem n12786_0_0j10 : SpanFeatureComponent (atomOwner ⟨12786,by decide⟩) 143 (⟨294723,409600,by decide,by decide⟩ : ℚ) (⟨63664289,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12786_valid endpointValue12787_valid endpointPass12786_10
theorem atomReplay12786 : Numerics.SpanFeatureBounds (atomOwner ⟨12786,by decide⟩) (atomSpan ⟨12786,by decide⟩) (atomLeft ⟨12786,by decide⟩) (atomRight ⟨12786,by decide⟩) := by
  have hs : atomSpan ⟨12786,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12786,by decide⟩ = (⟨294723,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12786,by decide⟩ = (⟨63664289,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12786_0_0j0
  · exact n12786_0_0j1
  · exact n12786_0_0j2
  · exact n12786_0_0j3
  · exact n12786_0_0j4
  · exact n12786_0_0j5
  · exact n12786_0_0j6
  · exact n12786_0_0j7
  · exact n12786_0_0j8
  · exact n12786_0_0j9
  · exact n12786_0_0j10
private theorem n12787_0_0j0 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t0
private theorem n12787_0_0j1 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t1
private theorem n12787_0_0j2 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t2
private theorem n12787_0_0j3 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t3
private theorem n12787_0_0j5 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t5
private theorem n12787_0_0j6 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12787_0_0v (fun _ => activeSpan143) n12787_0_0t6
private theorem n12787_0_0j7 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t7
private theorem n12787_0_0j8 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t8
private theorem n12787_0_0j9 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12787_0_0v (by simp) n12787_0_0t9
private theorem n12787_0_0j4 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12787_valid endpointValue12788_valid endpointPass12787_4
private theorem n12787_0_0j10 : SpanFeatureComponent (atomOwner ⟨12787,by decide⟩) 143 (⟨63664289,88473600,by decide,by decide⟩ : ℚ) (⟨1943,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12787_valid endpointValue12788_valid endpointPass12787_10
theorem atomReplay12787 : Numerics.SpanFeatureBounds (atomOwner ⟨12787,by decide⟩) (atomSpan ⟨12787,by decide⟩) (atomLeft ⟨12787,by decide⟩) (atomRight ⟨12787,by decide⟩) := by
  have hs : atomSpan ⟨12787,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12787,by decide⟩ = (⟨63664289,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12787,by decide⟩ = (⟨1943,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12787_0_0j0
  · exact n12787_0_0j1
  · exact n12787_0_0j2
  · exact n12787_0_0j3
  · exact n12787_0_0j4
  · exact n12787_0_0j5
  · exact n12787_0_0j6
  · exact n12787_0_0j7
  · exact n12787_0_0j8
  · exact n12787_0_0j9
  · exact n12787_0_0j10
private theorem n12788_0_0j0 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t0
private theorem n12788_0_0j1 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t1
private theorem n12788_0_0j2 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t2
private theorem n12788_0_0j3 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t3
private theorem n12788_0_0j5 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t5
private theorem n12788_0_0j6 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12788_0_0v (fun _ => activeSpan143) n12788_0_0t6
private theorem n12788_0_0j7 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t7
private theorem n12788_0_0j8 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t8
private theorem n12788_0_0j9 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12788_0_0v (by simp) n12788_0_0t9
private theorem n12788_0_0j4 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12788_valid endpointValue12789_valid endpointPass12788_4
private theorem n12788_0_0j10 : SpanFeatureComponent (atomOwner ⟨12788,by decide⟩) 143 (⟨1943,2700,by decide,by decide⟩ : ℚ) (⟨2358221,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12788_valid endpointValue12789_valid endpointPass12788_10
theorem atomReplay12788 : Numerics.SpanFeatureBounds (atomOwner ⟨12788,by decide⟩) (atomSpan ⟨12788,by decide⟩) (atomLeft ⟨12788,by decide⟩) (atomRight ⟨12788,by decide⟩) := by
  have hs : atomSpan ⟨12788,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12788,by decide⟩ = (⟨1943,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12788,by decide⟩ = (⟨2358221,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12788_0_0j0
  · exact n12788_0_0j1
  · exact n12788_0_0j2
  · exact n12788_0_0j3
  · exact n12788_0_0j4
  · exact n12788_0_0j5
  · exact n12788_0_0j6
  · exact n12788_0_0j7
  · exact n12788_0_0j8
  · exact n12788_0_0j9
  · exact n12788_0_0j10
private theorem n12789_0_0j0 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t0
private theorem n12789_0_0j1 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t1
private theorem n12789_0_0j2 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t2
private theorem n12789_0_0j3 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t3
private theorem n12789_0_0j5 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t5
private theorem n12789_0_0j6 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12789_0_0v (fun _ => activeSpan143) n12789_0_0t6
private theorem n12789_0_0j7 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t7
private theorem n12789_0_0j8 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t8
private theorem n12789_0_0j9 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12789_0_0v (by simp) n12789_0_0t9
private theorem n12789_0_0j4 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12789_valid endpointValue12790_valid endpointPass12789_4
private theorem n12789_0_0j10 : SpanFeatureComponent (atomOwner ⟨12789,by decide⟩) 143 (⟨2358221,3276800,by decide,by decide⟩ : ℚ) (⟨7959439,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12789_valid endpointValue12790_valid endpointPass12789_10
theorem atomReplay12789 : Numerics.SpanFeatureBounds (atomOwner ⟨12789,by decide⟩) (atomSpan ⟨12789,by decide⟩) (atomLeft ⟨12789,by decide⟩) (atomRight ⟨12789,by decide⟩) := by
  have hs : atomSpan ⟨12789,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12789,by decide⟩ = (⟨2358221,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12789,by decide⟩ = (⟨7959439,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12789_0_0j0
  · exact n12789_0_0j1
  · exact n12789_0_0j2
  · exact n12789_0_0j3
  · exact n12789_0_0j4
  · exact n12789_0_0j5
  · exact n12789_0_0j6
  · exact n12789_0_0j7
  · exact n12789_0_0j8
  · exact n12789_0_0j9
  · exact n12789_0_0j10
private theorem n12790_0_0j0 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t0
private theorem n12790_0_0j1 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t1
private theorem n12790_0_0j2 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t2
private theorem n12790_0_0j3 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t3
private theorem n12790_0_0j5 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t5
private theorem n12790_0_0j6 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12790_0_0v (fun _ => activeSpan143) n12790_0_0t6
private theorem n12790_0_0j7 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t7
private theorem n12790_0_0j8 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t8
private theorem n12790_0_0j9 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12790_0_0v (by simp) n12790_0_0t9
private theorem n12790_0_0j4 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12790_valid endpointValue12791_valid endpointPass12790_4
private theorem n12790_0_0j10 : SpanFeatureComponent (atomOwner ⟨12790,by decide⟩) 143 (⟨7959439,11059200,by decide,by decide⟩ : ℚ) (⟨63678853,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12790_valid endpointValue12791_valid endpointPass12790_10
theorem atomReplay12790 : Numerics.SpanFeatureBounds (atomOwner ⟨12790,by decide⟩) (atomSpan ⟨12790,by decide⟩) (atomLeft ⟨12790,by decide⟩) (atomRight ⟨12790,by decide⟩) := by
  have hs : atomSpan ⟨12790,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12790,by decide⟩ = (⟨7959439,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12790,by decide⟩ = (⟨63678853,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12790_0_0j0
  · exact n12790_0_0j1
  · exact n12790_0_0j2
  · exact n12790_0_0j3
  · exact n12790_0_0j4
  · exact n12790_0_0j5
  · exact n12790_0_0j6
  · exact n12790_0_0j7
  · exact n12790_0_0j8
  · exact n12790_0_0j9
  · exact n12790_0_0j10
private theorem n12791_0_0j0 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t0
private theorem n12791_0_0j1 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t1
private theorem n12791_0_0j2 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t2
private theorem n12791_0_0j3 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t3
private theorem n12791_0_0j5 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t5
private theorem n12791_0_0j6 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12791_0_0v (fun _ => activeSpan143) n12791_0_0t6
private theorem n12791_0_0j7 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t7
private theorem n12791_0_0j8 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t8
private theorem n12791_0_0j9 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12791_0_0v (by simp) n12791_0_0t9
private theorem n12791_0_0j4 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12791_valid endpointValue12792_valid endpointPass12791_4
private theorem n12791_0_0j10 : SpanFeatureComponent (atomOwner ⟨12791,by decide⟩) 143 (⟨63678853,88473600,by decide,by decide⟩ : ℚ) (⟨36853,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12791_valid endpointValue12792_valid endpointPass12791_10
theorem atomReplay12791 : Numerics.SpanFeatureBounds (atomOwner ⟨12791,by decide⟩) (atomSpan ⟨12791,by decide⟩) (atomLeft ⟨12791,by decide⟩) (atomRight ⟨12791,by decide⟩) := by
  have hs : atomSpan ⟨12791,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12791,by decide⟩ = (⟨63678853,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12791,by decide⟩ = (⟨36853,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12791_0_0j0
  · exact n12791_0_0j1
  · exact n12791_0_0j2
  · exact n12791_0_0j3
  · exact n12791_0_0j4
  · exact n12791_0_0j5
  · exact n12791_0_0j6
  · exact n12791_0_0j7
  · exact n12791_0_0j8
  · exact n12791_0_0j9
  · exact n12791_0_0j10
private theorem n12792_0_0j0 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t0
private theorem n12792_0_0j1 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t1
private theorem n12792_0_0j2 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t2
private theorem n12792_0_0j3 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t3
private theorem n12792_0_0j5 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t5
private theorem n12792_0_0j6 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12792_0_0v (fun _ => activeSpan143) n12792_0_0t6
private theorem n12792_0_0j7 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t7
private theorem n12792_0_0j8 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t8
private theorem n12792_0_0j9 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12792_0_0v (by simp) n12792_0_0t9
private theorem n12792_0_0j4 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12792_valid endpointValue12793_valid endpointPass12792_4
private theorem n12792_0_0j10 : SpanFeatureComponent (atomOwner ⟨12792,by decide⟩) 143 (⟨36853,51200,by decide,by decide⟩ : ℚ) (⟨63684899,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12792_valid endpointValue12793_valid endpointPass12792_10
theorem atomReplay12792 : Numerics.SpanFeatureBounds (atomOwner ⟨12792,by decide⟩) (atomSpan ⟨12792,by decide⟩) (atomLeft ⟨12792,by decide⟩) (atomRight ⟨12792,by decide⟩) := by
  have hs : atomSpan ⟨12792,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12792,by decide⟩ = (⟨36853,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12792,by decide⟩ = (⟨63684899,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12792_0_0j0
  · exact n12792_0_0j1
  · exact n12792_0_0j2
  · exact n12792_0_0j3
  · exact n12792_0_0j4
  · exact n12792_0_0j5
  · exact n12792_0_0j6
  · exact n12792_0_0j7
  · exact n12792_0_0j8
  · exact n12792_0_0j9
  · exact n12792_0_0j10
private theorem n12793_0_0j0 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t0
private theorem n12793_0_0j1 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t1
private theorem n12793_0_0j2 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t2
private theorem n12793_0_0j3 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t3
private theorem n12793_0_0j5 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t5
private theorem n12793_0_0j6 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12793_0_0v (fun _ => activeSpan143) n12793_0_0t6
private theorem n12793_0_0j7 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t7
private theorem n12793_0_0j8 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t8
private theorem n12793_0_0j9 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12793_0_0v (by simp) n12793_0_0t9
private theorem n12793_0_0j4 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12793_valid endpointValue12794_valid endpointPass12793_4
private theorem n12793_0_0j10 : SpanFeatureComponent (atomOwner ⟨12793,by decide⟩) 143 (⟨63684899,88473600,by decide,by decide⟩ : ℚ) (⟨7960949,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12793_valid endpointValue12794_valid endpointPass12793_10
theorem atomReplay12793 : Numerics.SpanFeatureBounds (atomOwner ⟨12793,by decide⟩) (atomSpan ⟨12793,by decide⟩) (atomLeft ⟨12793,by decide⟩) (atomRight ⟨12793,by decide⟩) := by
  have hs : atomSpan ⟨12793,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12793,by decide⟩ = (⟨63684899,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12793,by decide⟩ = (⟨7960949,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12793_0_0j0
  · exact n12793_0_0j1
  · exact n12793_0_0j2
  · exact n12793_0_0j3
  · exact n12793_0_0j4
  · exact n12793_0_0j5
  · exact n12793_0_0j6
  · exact n12793_0_0j7
  · exact n12793_0_0j8
  · exact n12793_0_0j9
  · exact n12793_0_0j10
private theorem n12794_0_0j0 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t0
private theorem n12794_0_0j1 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t1
private theorem n12794_0_0j2 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t2
private theorem n12794_0_0j3 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t3
private theorem n12794_0_0j5 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t5
private theorem n12794_0_0j6 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12794_0_0v (fun _ => activeSpan143) n12794_0_0t6
private theorem n12794_0_0j7 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t7
private theorem n12794_0_0j8 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t8
private theorem n12794_0_0j9 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12794_0_0v (by simp) n12794_0_0t9
private theorem n12794_0_0j4 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12794_valid endpointValue12795_valid endpointPass12794_4
private theorem n12794_0_0j10 : SpanFeatureComponent (atomOwner ⟨12794,by decide⟩) 143 (⟨7960949,11059200,by decide,by decide⟩ : ℚ) (⟨124399,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12794_valid endpointValue12795_valid endpointPass12794_10
theorem atomReplay12794 : Numerics.SpanFeatureBounds (atomOwner ⟨12794,by decide⟩) (atomSpan ⟨12794,by decide⟩) (atomLeft ⟨12794,by decide⟩) (atomRight ⟨12794,by decide⟩) := by
  have hs : atomSpan ⟨12794,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12794,by decide⟩ = (⟨7960949,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12794,by decide⟩ = (⟨124399,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12794_0_0j0
  · exact n12794_0_0j1
  · exact n12794_0_0j2
  · exact n12794_0_0j3
  · exact n12794_0_0j4
  · exact n12794_0_0j5
  · exact n12794_0_0j6
  · exact n12794_0_0j7
  · exact n12794_0_0j8
  · exact n12794_0_0j9
  · exact n12794_0_0j10
private theorem n12795_0_0j0 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t0
private theorem n12795_0_0j1 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t1
private theorem n12795_0_0j2 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t2
private theorem n12795_0_0j3 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t3
private theorem n12795_0_0j5 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t5
private theorem n12795_0_0j6 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12795_0_0v (fun _ => activeSpan143) n12795_0_0t6
private theorem n12795_0_0j7 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t7
private theorem n12795_0_0j8 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t8
private theorem n12795_0_0j9 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12795_0_0v (by simp) n12795_0_0t9
private theorem n12795_0_0j4 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12795_valid endpointValue12796_valid endpointPass12795_4
private theorem n12795_0_0j10 : SpanFeatureComponent (atomOwner ⟨12795,by decide⟩) 143 (⟨124399,172800,by decide,by decide⟩ : ℚ) (⟨294889,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12795_valid endpointValue12796_valid endpointPass12795_10
theorem atomReplay12795 : Numerics.SpanFeatureBounds (atomOwner ⟨12795,by decide⟩) (atomSpan ⟨12795,by decide⟩) (atomLeft ⟨12795,by decide⟩) (atomRight ⟨12795,by decide⟩) := by
  have hs : atomSpan ⟨12795,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12795,by decide⟩ = (⟨124399,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12795,by decide⟩ = (⟨294889,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12795_0_0j0
  · exact n12795_0_0j1
  · exact n12795_0_0j2
  · exact n12795_0_0j3
  · exact n12795_0_0j4
  · exact n12795_0_0j5
  · exact n12795_0_0j6
  · exact n12795_0_0j7
  · exact n12795_0_0j8
  · exact n12795_0_0j9
  · exact n12795_0_0j10
private theorem n12796_0_0j0 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t0
private theorem n12796_0_0j1 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t1
private theorem n12796_0_0j2 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t2
private theorem n12796_0_0j3 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t3
private theorem n12796_0_0j5 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t5
private theorem n12796_0_0j6 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12796_0_0v (fun _ => activeSpan143) n12796_0_0t6
private theorem n12796_0_0j7 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t7
private theorem n12796_0_0j8 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t8
private theorem n12796_0_0j9 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12796_0_0v (by simp) n12796_0_0t9
private theorem n12796_0_0j4 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12796_valid endpointValue12797_valid endpointPass12796_4
private theorem n12796_0_0j10 : SpanFeatureComponent (atomOwner ⟨12796,by decide⟩) 143 (⟨294889,409600,by decide,by decide⟩ : ℚ) (⟨995293,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12796_valid endpointValue12797_valid endpointPass12796_10
theorem atomReplay12796 : Numerics.SpanFeatureBounds (atomOwner ⟨12796,by decide⟩) (atomSpan ⟨12796,by decide⟩) (atomLeft ⟨12796,by decide⟩) (atomRight ⟨12796,by decide⟩) := by
  have hs : atomSpan ⟨12796,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12796,by decide⟩ = (⟨294889,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12796,by decide⟩ = (⟨995293,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12796_0_0j0
  · exact n12796_0_0j1
  · exact n12796_0_0j2
  · exact n12796_0_0j3
  · exact n12796_0_0j4
  · exact n12796_0_0j5
  · exact n12796_0_0j6
  · exact n12796_0_0j7
  · exact n12796_0_0j8
  · exact n12796_0_0j9
  · exact n12796_0_0j10
private theorem n12797_0_0j0 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t0
private theorem n12797_0_0j1 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t1
private theorem n12797_0_0j2 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t2
private theorem n12797_0_0j3 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t3
private theorem n12797_0_0j5 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t5
private theorem n12797_0_0j6 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12797_0_0v (fun _ => activeSpan143) n12797_0_0t6
private theorem n12797_0_0j7 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t7
private theorem n12797_0_0j8 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t8
private theorem n12797_0_0j9 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12797_0_0v (by simp) n12797_0_0t9
private theorem n12797_0_0j4 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12797_valid endpointValue12798_valid endpointPass12797_4
private theorem n12797_0_0j10 : SpanFeatureComponent (atomOwner ⟨12797,by decide⟩) 143 (⟨995293,1382400,by decide,by decide⟩ : ℚ) (⟨18,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12797_valid endpointValue12798_valid endpointPass12797_10
theorem atomReplay12797 : Numerics.SpanFeatureBounds (atomOwner ⟨12797,by decide⟩) (atomSpan ⟨12797,by decide⟩) (atomLeft ⟨12797,by decide⟩) (atomRight ⟨12797,by decide⟩) := by
  have hs : atomSpan ⟨12797,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12797,by decide⟩ = (⟨995293,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12797,by decide⟩ = (⟨18,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12797_0_0j0
  · exact n12797_0_0j1
  · exact n12797_0_0j2
  · exact n12797_0_0j3
  · exact n12797_0_0j4
  · exact n12797_0_0j5
  · exact n12797_0_0j6
  · exact n12797_0_0j7
  · exact n12797_0_0j8
  · exact n12797_0_0j9
  · exact n12797_0_0j10
private theorem n12798_0_0j0 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t0
private theorem n12798_0_0j1 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t1
private theorem n12798_0_0j2 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t2
private theorem n12798_0_0j3 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t3
private theorem n12798_0_0j5 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t5
private theorem n12798_0_0j6 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12798_0_0v (fun _ => activeSpan144) n12798_0_0t6
private theorem n12798_0_0j7 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t7
private theorem n12798_0_0j8 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t8
private theorem n12798_0_0j9 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12798_0_0v (by simp) n12798_0_0t9
private theorem n12798_0_0j4 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12798_valid endpointValue12799_valid endpointPass12798_4
private theorem n12798_0_0j10 : SpanFeatureComponent (atomOwner ⟨12798,by decide⟩) 144 (⟨18,25,by decide,by decide⟩ : ℚ) (⟨995363,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12798_valid endpointValue12799_valid endpointPass12798_10
theorem atomReplay12798 : Numerics.SpanFeatureBounds (atomOwner ⟨12798,by decide⟩) (atomSpan ⟨12798,by decide⟩) (atomLeft ⟨12798,by decide⟩) (atomRight ⟨12798,by decide⟩) := by
  have hs : atomSpan ⟨12798,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12798,by decide⟩ = (⟨18,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12798,by decide⟩ = (⟨995363,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12798_0_0j0
  · exact n12798_0_0j1
  · exact n12798_0_0j2
  · exact n12798_0_0j3
  · exact n12798_0_0j4
  · exact n12798_0_0j5
  · exact n12798_0_0j6
  · exact n12798_0_0j7
  · exact n12798_0_0j8
  · exact n12798_0_0j9
  · exact n12798_0_0j10
private theorem n12799_0_0j0 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t0
private theorem n12799_0_0j1 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t1
private theorem n12799_0_0j2 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t2
private theorem n12799_0_0j3 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t3
private theorem n12799_0_0j5 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t5
private theorem n12799_0_0j6 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12799_0_0v (fun _ => activeSpan144) n12799_0_0t6
private theorem n12799_0_0j7 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t7
private theorem n12799_0_0j8 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t8
private theorem n12799_0_0j9 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12799_0_0v (by simp) n12799_0_0t9
private theorem n12799_0_0j4 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12799_valid endpointValue12800_valid endpointPass12799_4
private theorem n12799_0_0j10 : SpanFeatureComponent (atomOwner ⟨12799,by decide⟩) 144 (⟨995363,1382400,by decide,by decide⟩ : ℚ) (⟨58987,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12799_valid endpointValue12800_valid endpointPass12799_10
theorem atomReplay12799 : Numerics.SpanFeatureBounds (atomOwner ⟨12799,by decide⟩) (atomSpan ⟨12799,by decide⟩) (atomLeft ⟨12799,by decide⟩) (atomRight ⟨12799,by decide⟩) := by
  have hs : atomSpan ⟨12799,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12799,by decide⟩ = (⟨995363,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12799,by decide⟩ = (⟨58987,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12799_0_0j0
  · exact n12799_0_0j1
  · exact n12799_0_0j2
  · exact n12799_0_0j3
  · exact n12799_0_0j4
  · exact n12799_0_0j5
  · exact n12799_0_0j6
  · exact n12799_0_0j7
  · exact n12799_0_0j8
  · exact n12799_0_0j9
  · exact n12799_0_0j10

theorem replayPart399 : CoversIndices AtomReplayed 12768 12800 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12768 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12768
  · intro h
    exact atomReplay12769
  · intro h
    exact atomReplay12770
  · intro h
    exact atomReplay12771
  · intro h
    exact atomReplay12772
  · intro h
    exact atomReplay12773
  · intro h
    exact atomReplay12774
  · intro h
    exact atomReplay12775
  · intro h
    exact atomReplay12776
  · intro h
    exact atomReplay12777
  · intro h
    exact atomReplay12778
  · intro h
    exact atomReplay12779
  · intro h
    exact atomReplay12780
  · intro h
    exact atomReplay12781
  · intro h
    exact atomReplay12782
  · intro h
    exact atomReplay12783
  · intro h
    exact atomReplay12784
  · intro h
    exact atomReplay12785
  · intro h
    exact atomReplay12786
  · intro h
    exact atomReplay12787
  · intro h
    exact atomReplay12788
  · intro h
    exact atomReplay12789
  · intro h
    exact atomReplay12790
  · intro h
    exact atomReplay12791
  · intro h
    exact atomReplay12792
  · intro h
    exact atomReplay12793
  · intro h
    exact atomReplay12794
  · intro h
    exact atomReplay12795
  · intro h
    exact atomReplay12796
  · intro h
    exact atomReplay12797
  · intro h
    exact atomReplay12798
  · intro h
    exact atomReplay12799
end Frankl.CertificateFeature
