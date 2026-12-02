import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part396
import Frankl.CertificateFeatureReplay.Part394
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12672_0_0j0 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t0
private theorem n12672_0_0j1 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t1
private theorem n12672_0_0j2 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t2
private theorem n12672_0_0j3 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t3
private theorem n12672_0_0j5 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t5
private theorem n12672_0_0j6 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12672_0_0v (fun _ => activeSpan142) n12672_0_0t6
private theorem n12672_0_0j7 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t7
private theorem n12672_0_0j8 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t8
private theorem n12672_0_0j9 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12672_0_0v (by simp) n12672_0_0t9
private theorem n12672_0_0j4 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12672_valid endpointValue12673_valid endpointPass12672_4
private theorem n12672_0_0j10 : SpanFeatureComponent (atomOwner ⟨12672,by decide⟩) 142 (⟨2340903,3276800,by decide,by decide⟩ : ℚ) (⟨987641,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12672_valid endpointValue12673_valid endpointPass12672_10
theorem atomReplay12672 : Numerics.SpanFeatureBounds (atomOwner ⟨12672,by decide⟩) (atomSpan ⟨12672,by decide⟩) (atomLeft ⟨12672,by decide⟩) (atomRight ⟨12672,by decide⟩) := by
  have hs : atomSpan ⟨12672,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12672,by decide⟩ = (⟨2340903,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12672,by decide⟩ = (⟨987641,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12672_0_0j0
  · exact n12672_0_0j1
  · exact n12672_0_0j2
  · exact n12672_0_0j3
  · exact n12672_0_0j4
  · exact n12672_0_0j5
  · exact n12672_0_0j6
  · exact n12672_0_0j7
  · exact n12672_0_0j8
  · exact n12672_0_0j9
  · exact n12672_0_0j10
private theorem n12673_0_0j0 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t0
private theorem n12673_0_0j1 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t1
private theorem n12673_0_0j2 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t2
private theorem n12673_0_0j3 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t3
private theorem n12673_0_0j5 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t5
private theorem n12673_0_0j6 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12673_0_0v (fun _ => activeSpan142) n12673_0_0t6
private theorem n12673_0_0j7 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t7
private theorem n12673_0_0j8 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t8
private theorem n12673_0_0j9 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12673_0_0v (by simp) n12673_0_0t9
private theorem n12673_0_0j4 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12673_valid endpointValue12674_valid endpointPass12673_4
private theorem n12673_0_0j10 : SpanFeatureComponent (atomOwner ⟨12673,by decide⟩) 142 (⟨987641,1382400,by decide,by decide⟩ : ℚ) (⟨11707,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12673_valid endpointValue12674_valid endpointPass12673_10
theorem atomReplay12673 : Numerics.SpanFeatureBounds (atomOwner ⟨12673,by decide⟩) (atomSpan ⟨12673,by decide⟩) (atomLeft ⟨12673,by decide⟩) (atomRight ⟨12673,by decide⟩) := by
  have hs : atomSpan ⟨12673,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12673,by decide⟩ = (⟨987641,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12673,by decide⟩ = (⟨11707,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12673_0_0j0
  · exact n12673_0_0j1
  · exact n12673_0_0j2
  · exact n12673_0_0j3
  · exact n12673_0_0j4
  · exact n12673_0_0j5
  · exact n12673_0_0j6
  · exact n12673_0_0j7
  · exact n12673_0_0j8
  · exact n12673_0_0j9
  · exact n12673_0_0j10
private theorem n12674_0_0j0 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t0
private theorem n12674_0_0j1 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t1
private theorem n12674_0_0j2 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t2
private theorem n12674_0_0j3 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t3
private theorem n12674_0_0j5 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t5
private theorem n12674_0_0j6 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12674_0_0v (fun _ => activeSpan142) n12674_0_0t6
private theorem n12674_0_0j7 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t7
private theorem n12674_0_0j8 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t8
private theorem n12674_0_0j9 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12674_0_0v (by simp) n12674_0_0t9
private theorem n12674_0_0j4 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12674_valid endpointValue12675_valid endpointPass12674_4
private theorem n12674_0_0j10 : SpanFeatureComponent (atomOwner ⟨12674,by decide⟩) 142 (⟨11707,16384,by decide,by decide⟩ : ℚ) (⟨3859,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12674_valid endpointValue12675_valid endpointPass12674_10
theorem atomReplay12674 : Numerics.SpanFeatureBounds (atomOwner ⟨12674,by decide⟩) (atomSpan ⟨12674,by decide⟩) (atomLeft ⟨12674,by decide⟩) (atomRight ⟨12674,by decide⟩) := by
  have hs : atomSpan ⟨12674,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12674,by decide⟩ = (⟨11707,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12674,by decide⟩ = (⟨3859,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12674_0_0j0
  · exact n12674_0_0j1
  · exact n12674_0_0j2
  · exact n12674_0_0j3
  · exact n12674_0_0j4
  · exact n12674_0_0j5
  · exact n12674_0_0j6
  · exact n12674_0_0j7
  · exact n12674_0_0j8
  · exact n12674_0_0j9
  · exact n12674_0_0j10
private theorem n12675_0_0j0 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t0
private theorem n12675_0_0j1 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t1
private theorem n12675_0_0j2 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t2
private theorem n12675_0_0j3 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t3
private theorem n12675_0_0j5 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t5
private theorem n12675_0_0j6 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12675_0_0v (fun _ => activeSpan142) n12675_0_0t6
private theorem n12675_0_0j7 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t7
private theorem n12675_0_0j8 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t8
private theorem n12675_0_0j9 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12675_0_0v (by simp) n12675_0_0t9
private theorem n12675_0_0j4 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12675_valid endpointValue12676_valid endpointPass12675_4
private theorem n12675_0_0j10 : SpanFeatureComponent (atomOwner ⟨12675,by decide⟩) 142 (⟨3859,5400,by decide,by decide⟩ : ℚ) (⟨7904143,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12675_valid endpointValue12676_valid endpointPass12675_10
theorem atomReplay12675 : Numerics.SpanFeatureBounds (atomOwner ⟨12675,by decide⟩) (atomSpan ⟨12675,by decide⟩) (atomLeft ⟨12675,by decide⟩) (atomRight ⟨12675,by decide⟩) := by
  have hs : atomSpan ⟨12675,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12675,by decide⟩ = (⟨3859,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12675,by decide⟩ = (⟨7904143,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12675_0_0j0
  · exact n12675_0_0j1
  · exact n12675_0_0j2
  · exact n12675_0_0j3
  · exact n12675_0_0j4
  · exact n12675_0_0j5
  · exact n12675_0_0j6
  · exact n12675_0_0j7
  · exact n12675_0_0j8
  · exact n12675_0_0j9
  · exact n12675_0_0j10
private theorem n12676_0_0j0 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t0
private theorem n12676_0_0j1 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t1
private theorem n12676_0_0j2 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t2
private theorem n12676_0_0j3 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t3
private theorem n12676_0_0j5 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t5
private theorem n12676_0_0j6 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12676_0_0v (fun _ => activeSpan142) n12676_0_0t6
private theorem n12676_0_0j7 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t7
private theorem n12676_0_0j8 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t8
private theorem n12676_0_0j9 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12676_0_0v (by simp) n12676_0_0t9
private theorem n12676_0_0j4 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12676_valid endpointValue12677_valid endpointPass12676_4
private theorem n12676_0_0j10 : SpanFeatureComponent (atomOwner ⟨12676,by decide⟩) 142 (⟨7904143,11059200,by decide,by decide⟩ : ℚ) (⟨36597,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12676_valid endpointValue12677_valid endpointPass12676_10
theorem atomReplay12676 : Numerics.SpanFeatureBounds (atomOwner ⟨12676,by decide⟩) (atomSpan ⟨12676,by decide⟩) (atomLeft ⟨12676,by decide⟩) (atomRight ⟨12676,by decide⟩) := by
  have hs : atomSpan ⟨12676,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12676,by decide⟩ = (⟨7904143,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12676,by decide⟩ = (⟨36597,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12676_0_0j0
  · exact n12676_0_0j1
  · exact n12676_0_0j2
  · exact n12676_0_0j3
  · exact n12676_0_0j4
  · exact n12676_0_0j5
  · exact n12676_0_0j6
  · exact n12676_0_0j7
  · exact n12676_0_0j8
  · exact n12676_0_0j9
  · exact n12676_0_0j10
private theorem n12677_0_0j0 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t0
private theorem n12677_0_0j1 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t1
private theorem n12677_0_0j2 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t2
private theorem n12677_0_0j3 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t3
private theorem n12677_0_0j5 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t5
private theorem n12677_0_0j6 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12677_0_0v (fun _ => activeSpan142) n12677_0_0t6
private theorem n12677_0_0j7 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t7
private theorem n12677_0_0j8 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t8
private theorem n12677_0_0j9 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12677_0_0v (by simp) n12677_0_0t9
private theorem n12677_0_0j4 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12677_valid endpointValue12678_valid endpointPass12677_4
private theorem n12677_0_0j10 : SpanFeatureComponent (atomOwner ⟨12677,by decide⟩) 142 (⟨36597,51200,by decide,by decide⟩ : ℚ) (⟨7905653,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12677_valid endpointValue12678_valid endpointPass12677_10
theorem atomReplay12677 : Numerics.SpanFeatureBounds (atomOwner ⟨12677,by decide⟩) (atomSpan ⟨12677,by decide⟩) (atomLeft ⟨12677,by decide⟩) (atomRight ⟨12677,by decide⟩) := by
  have hs : atomSpan ⟨12677,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12677,by decide⟩ = (⟨36597,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12677,by decide⟩ = (⟨7905653,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12677_0_0j0
  · exact n12677_0_0j1
  · exact n12677_0_0j2
  · exact n12677_0_0j3
  · exact n12677_0_0j4
  · exact n12677_0_0j5
  · exact n12677_0_0j6
  · exact n12677_0_0j7
  · exact n12677_0_0j8
  · exact n12677_0_0j9
  · exact n12677_0_0j10
private theorem n12678_0_0j0 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t0
private theorem n12678_0_0j1 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t1
private theorem n12678_0_0j2 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t2
private theorem n12678_0_0j3 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t3
private theorem n12678_0_0j5 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t5
private theorem n12678_0_0j6 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12678_0_0v (fun _ => activeSpan142) n12678_0_0t6
private theorem n12678_0_0j7 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t7
private theorem n12678_0_0j8 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t8
private theorem n12678_0_0j9 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12678_0_0v (by simp) n12678_0_0t9
private theorem n12678_0_0j4 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12678_valid endpointValue12679_valid endpointPass12678_4
private theorem n12678_0_0j10 : SpanFeatureComponent (atomOwner ⟨12678,by decide⟩) 142 (⟨7905653,11059200,by decide,by decide⟩ : ℚ) (⟨24707,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12678_valid endpointValue12679_valid endpointPass12678_10
theorem atomReplay12678 : Numerics.SpanFeatureBounds (atomOwner ⟨12678,by decide⟩) (atomSpan ⟨12678,by decide⟩) (atomLeft ⟨12678,by decide⟩) (atomRight ⟨12678,by decide⟩) := by
  have hs : atomSpan ⟨12678,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12678,by decide⟩ = (⟨7905653,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12678,by decide⟩ = (⟨24707,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12678_0_0j0
  · exact n12678_0_0j1
  · exact n12678_0_0j2
  · exact n12678_0_0j3
  · exact n12678_0_0j4
  · exact n12678_0_0j5
  · exact n12678_0_0j6
  · exact n12678_0_0j7
  · exact n12678_0_0j8
  · exact n12678_0_0j9
  · exact n12678_0_0j10
private theorem n12679_0_0j0 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t0
private theorem n12679_0_0j1 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t1
private theorem n12679_0_0j2 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t2
private theorem n12679_0_0j3 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t3
private theorem n12679_0_0j5 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t5
private theorem n12679_0_0j6 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12679_0_0v (fun _ => activeSpan142) n12679_0_0t6
private theorem n12679_0_0j7 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t7
private theorem n12679_0_0j8 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t8
private theorem n12679_0_0j9 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12679_0_0v (by simp) n12679_0_0t9
private theorem n12679_0_0j4 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12679_valid endpointValue12680_valid endpointPass12679_4
private theorem n12679_0_0j10 : SpanFeatureComponent (atomOwner ⟨12679,by decide⟩) 142 (⟨24707,34560,by decide,by decide⟩ : ℚ) (⟨143,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12679_valid endpointValue12680_valid endpointPass12679_10
theorem atomReplay12679 : Numerics.SpanFeatureBounds (atomOwner ⟨12679,by decide⟩) (atomSpan ⟨12679,by decide⟩) (atomLeft ⟨12679,by decide⟩) (atomRight ⟨12679,by decide⟩) := by
  have hs : atomSpan ⟨12679,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12679,by decide⟩ = (⟨24707,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12679,by decide⟩ = (⟨143,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12679_0_0j0
  · exact n12679_0_0j1
  · exact n12679_0_0j2
  · exact n12679_0_0j3
  · exact n12679_0_0j4
  · exact n12679_0_0j5
  · exact n12679_0_0j6
  · exact n12679_0_0j7
  · exact n12679_0_0j8
  · exact n12679_0_0j9
  · exact n12679_0_0j10
private theorem n12680_0_0j0 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t0
private theorem n12680_0_0j1 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t1
private theorem n12680_0_0j2 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t2
private theorem n12680_0_0j3 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t3
private theorem n12680_0_0j5 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t5
private theorem n12680_0_0j6 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12680_0_0v (fun _ => activeSpan143) n12680_0_0t6
private theorem n12680_0_0j7 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t7
private theorem n12680_0_0j8 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t8
private theorem n12680_0_0j9 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12680_0_0v (by simp) n12680_0_0t9
private theorem n12680_0_0j4 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12680_valid endpointValue12681_valid endpointPass12680_4
private theorem n12680_0_0j10 : SpanFeatureComponent (atomOwner ⟨12680,by decide⟩) 143 (⟨143,200,by decide,by decide⟩ : ℚ) (⟨123569,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12680_valid endpointValue12681_valid endpointPass12680_10
theorem atomReplay12680 : Numerics.SpanFeatureBounds (atomOwner ⟨12680,by decide⟩) (atomSpan ⟨12680,by decide⟩) (atomLeft ⟨12680,by decide⟩) (atomRight ⟨12680,by decide⟩) := by
  have hs : atomSpan ⟨12680,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12680,by decide⟩ = (⟨143,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12680,by decide⟩ = (⟨123569,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12680_0_0j0
  · exact n12680_0_0j1
  · exact n12680_0_0j2
  · exact n12680_0_0j3
  · exact n12680_0_0j4
  · exact n12680_0_0j5
  · exact n12680_0_0j6
  · exact n12680_0_0j7
  · exact n12680_0_0j8
  · exact n12680_0_0j9
  · exact n12680_0_0j10
private theorem n12681_0_0j0 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t0
private theorem n12681_0_0j1 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t1
private theorem n12681_0_0j2 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t2
private theorem n12681_0_0j3 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t3
private theorem n12681_0_0j5 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t5
private theorem n12681_0_0j6 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12681_0_0v (fun _ => activeSpan143) n12681_0_0t6
private theorem n12681_0_0j7 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t7
private theorem n12681_0_0j8 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t8
private theorem n12681_0_0j9 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12681_0_0v (by simp) n12681_0_0t9
private theorem n12681_0_0j4 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12681_valid endpointValue12682_valid endpointPass12681_4
private theorem n12681_0_0j10 : SpanFeatureComponent (atomOwner ⟨12681,by decide⟩) 143 (⟨123569,172800,by decide,by decide⟩ : ℚ) (⟨36619,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12681_valid endpointValue12682_valid endpointPass12681_10
theorem atomReplay12681 : Numerics.SpanFeatureBounds (atomOwner ⟨12681,by decide⟩) (atomSpan ⟨12681,by decide⟩) (atomLeft ⟨12681,by decide⟩) (atomRight ⟨12681,by decide⟩) := by
  have hs : atomSpan ⟨12681,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12681,by decide⟩ = (⟨123569,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12681,by decide⟩ = (⟨36619,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12681_0_0j0
  · exact n12681_0_0j1
  · exact n12681_0_0j2
  · exact n12681_0_0j3
  · exact n12681_0_0j4
  · exact n12681_0_0j5
  · exact n12681_0_0j6
  · exact n12681_0_0j7
  · exact n12681_0_0j8
  · exact n12681_0_0j9
  · exact n12681_0_0j10
private theorem n12682_0_0j0 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t0
private theorem n12682_0_0j1 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t1
private theorem n12682_0_0j2 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t2
private theorem n12682_0_0j3 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t3
private theorem n12682_0_0j5 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t5
private theorem n12682_0_0j6 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12682_0_0v (fun _ => activeSpan143) n12682_0_0t6
private theorem n12682_0_0j7 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t7
private theorem n12682_0_0j8 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t8
private theorem n12682_0_0j9 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12682_0_0v (by simp) n12682_0_0t9
private theorem n12682_0_0j4 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12682_valid endpointValue12683_valid endpointPass12682_4
private theorem n12682_0_0j10 : SpanFeatureComponent (atomOwner ⟨12682,by decide⟩) 143 (⟨36619,51200,by decide,by decide⟩ : ℚ) (⟨7910513,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12682_valid endpointValue12683_valid endpointPass12682_10
theorem atomReplay12682 : Numerics.SpanFeatureBounds (atomOwner ⟨12682,by decide⟩) (atomSpan ⟨12682,by decide⟩) (atomLeft ⟨12682,by decide⟩) (atomRight ⟨12682,by decide⟩) := by
  have hs : atomSpan ⟨12682,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12682,by decide⟩ = (⟨36619,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12682,by decide⟩ = (⟨7910513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12682_0_0j0
  · exact n12682_0_0j1
  · exact n12682_0_0j2
  · exact n12682_0_0j3
  · exact n12682_0_0j4
  · exact n12682_0_0j5
  · exact n12682_0_0j6
  · exact n12682_0_0j7
  · exact n12682_0_0j8
  · exact n12682_0_0j9
  · exact n12682_0_0j10
private theorem n12683_0_0j0 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t0
private theorem n12683_0_0j1 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t1
private theorem n12683_0_0j2 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t2
private theorem n12683_0_0j3 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t3
private theorem n12683_0_0j5 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t5
private theorem n12683_0_0j6 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12683_0_0v (fun _ => activeSpan143) n12683_0_0t6
private theorem n12683_0_0j7 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t7
private theorem n12683_0_0j8 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t8
private theorem n12683_0_0j9 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12683_0_0v (by simp) n12683_0_0t9
private theorem n12683_0_0j4 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12683_valid endpointValue12684_valid endpointPass12683_4
private theorem n12683_0_0j10 : SpanFeatureComponent (atomOwner ⟨12683,by decide⟩) 143 (⟨7910513,11059200,by decide,by decide⟩ : ℚ) (⟨3863,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12683_valid endpointValue12684_valid endpointPass12683_10
theorem atomReplay12683 : Numerics.SpanFeatureBounds (atomOwner ⟨12683,by decide⟩) (atomSpan ⟨12683,by decide⟩) (atomLeft ⟨12683,by decide⟩) (atomRight ⟨12683,by decide⟩) := by
  have hs : atomSpan ⟨12683,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12683,by decide⟩ = (⟨7910513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12683,by decide⟩ = (⟨3863,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12683_0_0j0
  · exact n12683_0_0j1
  · exact n12683_0_0j2
  · exact n12683_0_0j3
  · exact n12683_0_0j4
  · exact n12683_0_0j5
  · exact n12683_0_0j6
  · exact n12683_0_0j7
  · exact n12683_0_0j8
  · exact n12683_0_0j9
  · exact n12683_0_0j10
private theorem n12684_0_0j0 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t0
private theorem n12684_0_0j1 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t1
private theorem n12684_0_0j2 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t2
private theorem n12684_0_0j3 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t3
private theorem n12684_0_0j5 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t5
private theorem n12684_0_0j6 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12684_0_0v (fun _ => activeSpan143) n12684_0_0t6
private theorem n12684_0_0j7 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t7
private theorem n12684_0_0j8 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t8
private theorem n12684_0_0j9 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12684_0_0v (by simp) n12684_0_0t9
private theorem n12684_0_0j4 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12684_valid endpointValue12685_valid endpointPass12684_4
private theorem n12684_0_0j10 : SpanFeatureComponent (atomOwner ⟨12684,by decide⟩) 143 (⟨3863,5400,by decide,by decide⟩ : ℚ) (⟨293053,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12684_valid endpointValue12685_valid endpointPass12684_10
theorem atomReplay12684 : Numerics.SpanFeatureBounds (atomOwner ⟨12684,by decide⟩) (atomSpan ⟨12684,by decide⟩) (atomLeft ⟨12684,by decide⟩) (atomRight ⟨12684,by decide⟩) := by
  have hs : atomSpan ⟨12684,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12684,by decide⟩ = (⟨3863,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12684,by decide⟩ = (⟨293053,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12684_0_0j0
  · exact n12684_0_0j1
  · exact n12684_0_0j2
  · exact n12684_0_0j3
  · exact n12684_0_0j4
  · exact n12684_0_0j5
  · exact n12684_0_0j6
  · exact n12684_0_0j7
  · exact n12684_0_0j8
  · exact n12684_0_0j9
  · exact n12684_0_0j10
private theorem n12685_0_0j0 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t0
private theorem n12685_0_0j1 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t1
private theorem n12685_0_0j2 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t2
private theorem n12685_0_0j3 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t3
private theorem n12685_0_0j5 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t5
private theorem n12685_0_0j6 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12685_0_0v (fun _ => activeSpan143) n12685_0_0t6
private theorem n12685_0_0j7 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t7
private theorem n12685_0_0j8 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t8
private theorem n12685_0_0j9 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12685_0_0v (by simp) n12685_0_0t9
private theorem n12685_0_0j4 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12685_valid endpointValue12686_valid endpointPass12685_4
private theorem n12685_0_0j10 : SpanFeatureComponent (atomOwner ⟨12685,by decide⟩) 143 (⟨293053,409600,by decide,by decide⟩ : ℚ) (⟨989191,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12685_valid endpointValue12686_valid endpointPass12685_10
theorem atomReplay12685 : Numerics.SpanFeatureBounds (atomOwner ⟨12685,by decide⟩) (atomSpan ⟨12685,by decide⟩) (atomLeft ⟨12685,by decide⟩) (atomRight ⟨12685,by decide⟩) := by
  have hs : atomSpan ⟨12685,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12685,by decide⟩ = (⟨293053,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12685,by decide⟩ = (⟨989191,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12685_0_0j0
  · exact n12685_0_0j1
  · exact n12685_0_0j2
  · exact n12685_0_0j3
  · exact n12685_0_0j4
  · exact n12685_0_0j5
  · exact n12685_0_0j6
  · exact n12685_0_0j7
  · exact n12685_0_0j8
  · exact n12685_0_0j9
  · exact n12685_0_0j10
private theorem n12686_0_0j0 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t0
private theorem n12686_0_0j1 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t1
private theorem n12686_0_0j2 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t2
private theorem n12686_0_0j3 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t3
private theorem n12686_0_0j5 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t5
private theorem n12686_0_0j6 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12686_0_0v (fun _ => activeSpan143) n12686_0_0t6
private theorem n12686_0_0j7 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t7
private theorem n12686_0_0j8 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t8
private theorem n12686_0_0j9 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12686_0_0v (by simp) n12686_0_0t9
private theorem n12686_0_0j4 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12686_valid endpointValue12687_valid endpointPass12686_4
private theorem n12686_0_0j10 : SpanFeatureComponent (atomOwner ⟨12686,by decide⟩) 143 (⟨989191,1382400,by decide,by decide⟩ : ℚ) (⟨2344921,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12686_valid endpointValue12687_valid endpointPass12686_10
theorem atomReplay12686 : Numerics.SpanFeatureBounds (atomOwner ⟨12686,by decide⟩) (atomSpan ⟨12686,by decide⟩) (atomLeft ⟨12686,by decide⟩) (atomRight ⟨12686,by decide⟩) := by
  have hs : atomSpan ⟨12686,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12686,by decide⟩ = (⟨989191,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12686,by decide⟩ = (⟨2344921,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12686_0_0j0
  · exact n12686_0_0j1
  · exact n12686_0_0j2
  · exact n12686_0_0j3
  · exact n12686_0_0j4
  · exact n12686_0_0j5
  · exact n12686_0_0j6
  · exact n12686_0_0j7
  · exact n12686_0_0j8
  · exact n12686_0_0j9
  · exact n12686_0_0j10
private theorem n12687_0_0j0 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t0
private theorem n12687_0_0j1 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t1
private theorem n12687_0_0j2 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t2
private theorem n12687_0_0j3 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t3
private theorem n12687_0_0j5 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t5
private theorem n12687_0_0j6 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12687_0_0v (fun _ => activeSpan143) n12687_0_0t6
private theorem n12687_0_0j7 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t7
private theorem n12687_0_0j8 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t8
private theorem n12687_0_0j9 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12687_0_0v (by simp) n12687_0_0t9
private theorem n12687_0_0j4 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12687_valid endpointValue12688_valid endpointPass12687_4
private theorem n12687_0_0j10 : SpanFeatureComponent (atomOwner ⟨12687,by decide⟩) 143 (⟨2344921,3276800,by decide,by decide⟩ : ℚ) (⟨7914709,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12687_valid endpointValue12688_valid endpointPass12687_10
theorem atomReplay12687 : Numerics.SpanFeatureBounds (atomOwner ⟨12687,by decide⟩) (atomSpan ⟨12687,by decide⟩) (atomLeft ⟨12687,by decide⟩) (atomRight ⟨12687,by decide⟩) := by
  have hs : atomSpan ⟨12687,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12687,by decide⟩ = (⟨2344921,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12687,by decide⟩ = (⟨7914709,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12687_0_0j0
  · exact n12687_0_0j1
  · exact n12687_0_0j2
  · exact n12687_0_0j3
  · exact n12687_0_0j4
  · exact n12687_0_0j5
  · exact n12687_0_0j6
  · exact n12687_0_0j7
  · exact n12687_0_0j8
  · exact n12687_0_0j9
  · exact n12687_0_0j10
private theorem n12688_0_0j0 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t0
private theorem n12688_0_0j1 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t1
private theorem n12688_0_0j2 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t2
private theorem n12688_0_0j3 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t3
private theorem n12688_0_0j5 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t5
private theorem n12688_0_0j6 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12688_0_0v (fun _ => activeSpan143) n12688_0_0t6
private theorem n12688_0_0j7 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t7
private theorem n12688_0_0j8 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t8
private theorem n12688_0_0j9 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12688_0_0v (by simp) n12688_0_0t9
private theorem n12688_0_0j4 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12688_valid endpointValue12689_valid endpointPass12688_4
private theorem n12688_0_0j10 : SpanFeatureComponent (atomOwner ⟨12688,by decide⟩) 143 (⟨7914709,11059200,by decide,by decide⟩ : ℚ) (⟨63322633,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12688_valid endpointValue12689_valid endpointPass12688_10
theorem atomReplay12688 : Numerics.SpanFeatureBounds (atomOwner ⟨12688,by decide⟩) (atomSpan ⟨12688,by decide⟩) (atomLeft ⟨12688,by decide⟩) (atomRight ⟨12688,by decide⟩) := by
  have hs : atomSpan ⟨12688,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12688,by decide⟩ = (⟨7914709,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12688,by decide⟩ = (⟨63322633,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12688_0_0j0
  · exact n12688_0_0j1
  · exact n12688_0_0j2
  · exact n12688_0_0j3
  · exact n12688_0_0j4
  · exact n12688_0_0j5
  · exact n12688_0_0j6
  · exact n12688_0_0j7
  · exact n12688_0_0j8
  · exact n12688_0_0j9
  · exact n12688_0_0j10
private theorem n12689_0_0j0 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t0
private theorem n12689_0_0j1 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t1
private theorem n12689_0_0j2 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t2
private theorem n12689_0_0j3 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t3
private theorem n12689_0_0j5 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t5
private theorem n12689_0_0j6 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12689_0_0v (fun _ => activeSpan143) n12689_0_0t6
private theorem n12689_0_0j7 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t7
private theorem n12689_0_0j8 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t8
private theorem n12689_0_0j9 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12689_0_0v (by simp) n12689_0_0t9
private theorem n12689_0_0j4 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12689_valid endpointValue12690_valid endpointPass12689_4
private theorem n12689_0_0j10 : SpanFeatureComponent (atomOwner ⟨12689,by decide⟩) 143 (⟨63322633,88473600,by decide,by decide⟩ : ℚ) (⟨4581,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12689_valid endpointValue12690_valid endpointPass12689_10
theorem atomReplay12689 : Numerics.SpanFeatureBounds (atomOwner ⟨12689,by decide⟩) (atomSpan ⟨12689,by decide⟩) (atomLeft ⟨12689,by decide⟩) (atomRight ⟨12689,by decide⟩) := by
  have hs : atomSpan ⟨12689,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12689,by decide⟩ = (⟨63322633,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12689,by decide⟩ = (⟨4581,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12689_0_0j0
  · exact n12689_0_0j1
  · exact n12689_0_0j2
  · exact n12689_0_0j3
  · exact n12689_0_0j4
  · exact n12689_0_0j5
  · exact n12689_0_0j6
  · exact n12689_0_0j7
  · exact n12689_0_0j8
  · exact n12689_0_0j9
  · exact n12689_0_0j10
private theorem n12690_0_0j0 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t0
private theorem n12690_0_0j1 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t1
private theorem n12690_0_0j2 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t2
private theorem n12690_0_0j3 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t3
private theorem n12690_0_0j5 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t5
private theorem n12690_0_0j6 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12690_0_0v (fun _ => activeSpan143) n12690_0_0t6
private theorem n12690_0_0j7 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t7
private theorem n12690_0_0j8 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t8
private theorem n12690_0_0j9 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12690_0_0v (by simp) n12690_0_0t9
private theorem n12690_0_0j4 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12690_valid endpointValue12691_valid endpointPass12690_4
private theorem n12690_0_0j10 : SpanFeatureComponent (atomOwner ⟨12690,by decide⟩) 143 (⟨4581,6400,by decide,by decide⟩ : ℚ) (⟨63332999,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12690_valid endpointValue12691_valid endpointPass12690_10
theorem atomReplay12690 : Numerics.SpanFeatureBounds (atomOwner ⟨12690,by decide⟩) (atomSpan ⟨12690,by decide⟩) (atomLeft ⟨12690,by decide⟩) (atomRight ⟨12690,by decide⟩) := by
  have hs : atomSpan ⟨12690,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12690,by decide⟩ = (⟨4581,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12690,by decide⟩ = (⟨63332999,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12690_0_0j0
  · exact n12690_0_0j1
  · exact n12690_0_0j2
  · exact n12690_0_0j3
  · exact n12690_0_0j4
  · exact n12690_0_0j5
  · exact n12690_0_0j6
  · exact n12690_0_0j7
  · exact n12690_0_0j8
  · exact n12690_0_0j9
  · exact n12690_0_0j10
private theorem n12691_0_0j0 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t0
private theorem n12691_0_0j1 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t1
private theorem n12691_0_0j2 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t2
private theorem n12691_0_0j3 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t3
private theorem n12691_0_0j5 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t5
private theorem n12691_0_0j6 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12691_0_0v (fun _ => activeSpan143) n12691_0_0t6
private theorem n12691_0_0j7 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t7
private theorem n12691_0_0j8 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t8
private theorem n12691_0_0j9 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12691_0_0v (by simp) n12691_0_0t9
private theorem n12691_0_0j4 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12691_valid endpointValue12692_valid endpointPass12691_4
private theorem n12691_0_0j10 : SpanFeatureComponent (atomOwner ⟨12691,by decide⟩) 143 (⟨63332999,88473600,by decide,by decide⟩ : ℚ) (⟨7917299,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12691_valid endpointValue12692_valid endpointPass12691_10
theorem atomReplay12691 : Numerics.SpanFeatureBounds (atomOwner ⟨12691,by decide⟩) (atomSpan ⟨12691,by decide⟩) (atomLeft ⟨12691,by decide⟩) (atomRight ⟨12691,by decide⟩) := by
  have hs : atomSpan ⟨12691,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12691,by decide⟩ = (⟨63332999,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12691,by decide⟩ = (⟨7917299,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12691_0_0j0
  · exact n12691_0_0j1
  · exact n12691_0_0j2
  · exact n12691_0_0j3
  · exact n12691_0_0j4
  · exact n12691_0_0j5
  · exact n12691_0_0j6
  · exact n12691_0_0j7
  · exact n12691_0_0j8
  · exact n12691_0_0j9
  · exact n12691_0_0j10
private theorem n12692_0_0j0 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t0
private theorem n12692_0_0j1 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t1
private theorem n12692_0_0j2 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t2
private theorem n12692_0_0j3 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t3
private theorem n12692_0_0j5 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t5
private theorem n12692_0_0j6 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12692_0_0v (fun _ => activeSpan143) n12692_0_0t6
private theorem n12692_0_0j7 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t7
private theorem n12692_0_0j8 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t8
private theorem n12692_0_0j9 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12692_0_0v (by simp) n12692_0_0t9
private theorem n12692_0_0j4 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12692_valid endpointValue12693_valid endpointPass12692_4
private theorem n12692_0_0j10 : SpanFeatureComponent (atomOwner ⟨12692,by decide⟩) 143 (⟨7917299,11059200,by decide,by decide⟩ : ℚ) (⟨2346071,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12692_valid endpointValue12693_valid endpointPass12692_10
theorem atomReplay12692 : Numerics.SpanFeatureBounds (atomOwner ⟨12692,by decide⟩) (atomSpan ⟨12692,by decide⟩) (atomLeft ⟨12692,by decide⟩) (atomRight ⟨12692,by decide⟩) := by
  have hs : atomSpan ⟨12692,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12692,by decide⟩ = (⟨7917299,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12692,by decide⟩ = (⟨2346071,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12692_0_0j0
  · exact n12692_0_0j1
  · exact n12692_0_0j2
  · exact n12692_0_0j3
  · exact n12692_0_0j4
  · exact n12692_0_0j5
  · exact n12692_0_0j6
  · exact n12692_0_0j7
  · exact n12692_0_0j8
  · exact n12692_0_0j9
  · exact n12692_0_0j10
private theorem n12693_0_0j0 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t0
private theorem n12693_0_0j1 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t1
private theorem n12693_0_0j2 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t2
private theorem n12693_0_0j3 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t3
private theorem n12693_0_0j5 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t5
private theorem n12693_0_0j6 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12693_0_0v (fun _ => activeSpan143) n12693_0_0t6
private theorem n12693_0_0j7 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t7
private theorem n12693_0_0j8 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t8
private theorem n12693_0_0j9 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12693_0_0v (by simp) n12693_0_0t9
private theorem n12693_0_0j4 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12693_valid endpointValue12694_valid endpointPass12693_4
private theorem n12693_0_0j10 : SpanFeatureComponent (atomOwner ⟨12693,by decide⟩) 143 (⟨2346071,3276800,by decide,by decide⟩ : ℚ) (⟨989837,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12693_valid endpointValue12694_valid endpointPass12693_10
theorem atomReplay12693 : Numerics.SpanFeatureBounds (atomOwner ⟨12693,by decide⟩) (atomSpan ⟨12693,by decide⟩) (atomLeft ⟨12693,by decide⟩) (atomRight ⟨12693,by decide⟩) := by
  have hs : atomSpan ⟨12693,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12693,by decide⟩ = (⟨2346071,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12693,by decide⟩ = (⟨989837,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12693_0_0j0
  · exact n12693_0_0j1
  · exact n12693_0_0j2
  · exact n12693_0_0j3
  · exact n12693_0_0j4
  · exact n12693_0_0j5
  · exact n12693_0_0j6
  · exact n12693_0_0j7
  · exact n12693_0_0j8
  · exact n12693_0_0j9
  · exact n12693_0_0j10
private theorem n12694_0_0j0 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t0
private theorem n12694_0_0j1 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t1
private theorem n12694_0_0j2 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t2
private theorem n12694_0_0j3 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t3
private theorem n12694_0_0j5 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t5
private theorem n12694_0_0j6 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12694_0_0v (fun _ => activeSpan143) n12694_0_0t6
private theorem n12694_0_0j7 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t7
private theorem n12694_0_0j8 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t8
private theorem n12694_0_0j9 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12694_0_0v (by simp) n12694_0_0t9
private theorem n12694_0_0j4 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12694_valid endpointValue12695_valid endpointPass12694_4
private theorem n12694_0_0j10 : SpanFeatureComponent (atomOwner ⟨12694,by decide⟩) 143 (⟨989837,1382400,by decide,by decide⟩ : ℚ) (⟨63355339,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12694_valid endpointValue12695_valid endpointPass12694_10
theorem atomReplay12694 : Numerics.SpanFeatureBounds (atomOwner ⟨12694,by decide⟩) (atomSpan ⟨12694,by decide⟩) (atomLeft ⟨12694,by decide⟩) (atomRight ⟨12694,by decide⟩) := by
  have hs : atomSpan ⟨12694,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12694,by decide⟩ = (⟨989837,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12694,by decide⟩ = (⟨63355339,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12694_0_0j0
  · exact n12694_0_0j1
  · exact n12694_0_0j2
  · exact n12694_0_0j3
  · exact n12694_0_0j4
  · exact n12694_0_0j5
  · exact n12694_0_0j6
  · exact n12694_0_0j7
  · exact n12694_0_0j8
  · exact n12694_0_0j9
  · exact n12694_0_0j10
private theorem n12695_0_0j0 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t0
private theorem n12695_0_0j1 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t1
private theorem n12695_0_0j2 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t2
private theorem n12695_0_0j3 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t3
private theorem n12695_0_0j5 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t5
private theorem n12695_0_0j6 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12695_0_0v (fun _ => activeSpan143) n12695_0_0t6
private theorem n12695_0_0j7 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t7
private theorem n12695_0_0j8 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t8
private theorem n12695_0_0j9 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12695_0_0v (by simp) n12695_0_0t9
private theorem n12695_0_0j4 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12695_valid endpointValue12696_valid endpointPass12695_4
private theorem n12695_0_0j10 : SpanFeatureComponent (atomOwner ⟨12695,by decide⟩) 143 (⟨63355339,88473600,by decide,by decide⟩ : ℚ) (⟨293339,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12695_valid endpointValue12696_valid endpointPass12695_10
theorem atomReplay12695 : Numerics.SpanFeatureBounds (atomOwner ⟨12695,by decide⟩) (atomSpan ⟨12695,by decide⟩) (atomLeft ⟨12695,by decide⟩) (atomRight ⟨12695,by decide⟩) := by
  have hs : atomSpan ⟨12695,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12695,by decide⟩ = (⟨63355339,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12695,by decide⟩ = (⟨293339,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12695_0_0j0
  · exact n12695_0_0j1
  · exact n12695_0_0j2
  · exact n12695_0_0j3
  · exact n12695_0_0j4
  · exact n12695_0_0j5
  · exact n12695_0_0j6
  · exact n12695_0_0j7
  · exact n12695_0_0j8
  · exact n12695_0_0j9
  · exact n12695_0_0j10
private theorem n12696_0_0j0 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t0
private theorem n12696_0_0j1 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t1
private theorem n12696_0_0j2 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t2
private theorem n12696_0_0j3 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t3
private theorem n12696_0_0j5 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t5
private theorem n12696_0_0j6 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12696_0_0v (fun _ => activeSpan143) n12696_0_0t6
private theorem n12696_0_0j7 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t7
private theorem n12696_0_0j8 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t8
private theorem n12696_0_0j9 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12696_0_0v (by simp) n12696_0_0t9
private theorem n12696_0_0j4 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12696_valid endpointValue12697_valid endpointPass12696_4
private theorem n12696_0_0j10 : SpanFeatureComponent (atomOwner ⟨12696,by decide⟩) 143 (⟨293339,409600,by decide,by decide⟩ : ℚ) (⟨63367217,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12696_valid endpointValue12697_valid endpointPass12696_10
theorem atomReplay12696 : Numerics.SpanFeatureBounds (atomOwner ⟨12696,by decide⟩) (atomSpan ⟨12696,by decide⟩) (atomLeft ⟨12696,by decide⟩) (atomRight ⟨12696,by decide⟩) := by
  have hs : atomSpan ⟨12696,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12696,by decide⟩ = (⟨293339,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12696,by decide⟩ = (⟨63367217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12696_0_0j0
  · exact n12696_0_0j1
  · exact n12696_0_0j2
  · exact n12696_0_0j3
  · exact n12696_0_0j4
  · exact n12696_0_0j5
  · exact n12696_0_0j6
  · exact n12696_0_0j7
  · exact n12696_0_0j8
  · exact n12696_0_0j9
  · exact n12696_0_0j10
private theorem n12697_0_0j0 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t0
private theorem n12697_0_0j1 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t1
private theorem n12697_0_0j2 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t2
private theorem n12697_0_0j3 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t3
private theorem n12697_0_0j5 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t5
private theorem n12697_0_0j6 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12697_0_0v (fun _ => activeSpan143) n12697_0_0t6
private theorem n12697_0_0j7 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t7
private theorem n12697_0_0j8 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t8
private theorem n12697_0_0j9 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12697_0_0v (by simp) n12697_0_0t9
private theorem n12697_0_0j4 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12697_valid endpointValue12698_valid endpointPass12697_4
private theorem n12697_0_0j10 : SpanFeatureComponent (atomOwner ⟨12697,by decide⟩) 143 (⟨63367217,88473600,by decide,by decide⟩ : ℚ) (⟨967,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12697_valid endpointValue12698_valid endpointPass12697_10
theorem atomReplay12697 : Numerics.SpanFeatureBounds (atomOwner ⟨12697,by decide⟩) (atomSpan ⟨12697,by decide⟩) (atomLeft ⟨12697,by decide⟩) (atomRight ⟨12697,by decide⟩) := by
  have hs : atomSpan ⟨12697,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12697,by decide⟩ = (⟨63367217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12697,by decide⟩ = (⟨967,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12697_0_0j0
  · exact n12697_0_0j1
  · exact n12697_0_0j2
  · exact n12697_0_0j3
  · exact n12697_0_0j4
  · exact n12697_0_0j5
  · exact n12697_0_0j6
  · exact n12697_0_0j7
  · exact n12697_0_0j8
  · exact n12697_0_0j9
  · exact n12697_0_0j10
private theorem n12698_0_0j0 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t0
private theorem n12698_0_0j1 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t1
private theorem n12698_0_0j2 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t2
private theorem n12698_0_0j3 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t3
private theorem n12698_0_0j5 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t5
private theorem n12698_0_0j6 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12698_0_0v (fun _ => activeSpan143) n12698_0_0t6
private theorem n12698_0_0j7 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t7
private theorem n12698_0_0j8 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t8
private theorem n12698_0_0j9 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12698_0_0v (by simp) n12698_0_0t9
private theorem n12698_0_0j4 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12698_valid endpointValue12699_valid endpointPass12698_4
private theorem n12698_0_0j10 : SpanFeatureComponent (atomOwner ⟨12698,by decide⟩) 143 (⟨967,1350,by decide,by decide⟩ : ℚ) (⟨2347389,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12698_valid endpointValue12699_valid endpointPass12698_10
theorem atomReplay12698 : Numerics.SpanFeatureBounds (atomOwner ⟨12698,by decide⟩) (atomSpan ⟨12698,by decide⟩) (atomLeft ⟨12698,by decide⟩) (atomRight ⟨12698,by decide⟩) := by
  have hs : atomSpan ⟨12698,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12698,by decide⟩ = (⟨967,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12698,by decide⟩ = (⟨2347389,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12698_0_0j0
  · exact n12698_0_0j1
  · exact n12698_0_0j2
  · exact n12698_0_0j3
  · exact n12698_0_0j4
  · exact n12698_0_0j5
  · exact n12698_0_0j6
  · exact n12698_0_0j7
  · exact n12698_0_0j8
  · exact n12698_0_0j9
  · exact n12698_0_0j10
private theorem n12699_0_0j0 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t0
private theorem n12699_0_0j1 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t1
private theorem n12699_0_0j2 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t2
private theorem n12699_0_0j3 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t3
private theorem n12699_0_0j5 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t5
private theorem n12699_0_0j6 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12699_0_0v (fun _ => activeSpan143) n12699_0_0t6
private theorem n12699_0_0j7 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t7
private theorem n12699_0_0j8 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t8
private theorem n12699_0_0j9 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12699_0_0v (by simp) n12699_0_0t9
private theorem n12699_0_0j4 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12699_valid endpointValue12700_valid endpointPass12699_4
private theorem n12699_0_0j10 : SpanFeatureComponent (atomOwner ⟨12699,by decide⟩) 143 (⟨2347389,3276800,by decide,by decide⟩ : ℚ) (⟨7923223,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12699_valid endpointValue12700_valid endpointPass12699_10
theorem atomReplay12699 : Numerics.SpanFeatureBounds (atomOwner ⟨12699,by decide⟩) (atomSpan ⟨12699,by decide⟩) (atomLeft ⟨12699,by decide⟩) (atomRight ⟨12699,by decide⟩) := by
  have hs : atomSpan ⟨12699,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12699,by decide⟩ = (⟨2347389,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12699,by decide⟩ = (⟨7923223,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12699_0_0j0
  · exact n12699_0_0j1
  · exact n12699_0_0j2
  · exact n12699_0_0j3
  · exact n12699_0_0j4
  · exact n12699_0_0j5
  · exact n12699_0_0j6
  · exact n12699_0_0j7
  · exact n12699_0_0j8
  · exact n12699_0_0j9
  · exact n12699_0_0j10
private theorem n12700_0_0j0 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t0
private theorem n12700_0_0j1 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t1
private theorem n12700_0_0j2 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t2
private theorem n12700_0_0j3 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t3
private theorem n12700_0_0j5 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t5
private theorem n12700_0_0j6 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12700_0_0v (fun _ => activeSpan143) n12700_0_0t6
private theorem n12700_0_0j7 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t7
private theorem n12700_0_0j8 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t8
private theorem n12700_0_0j9 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12700_0_0v (by simp) n12700_0_0t9
private theorem n12700_0_0j4 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12700_valid endpointValue12701_valid endpointPass12700_4
private theorem n12700_0_0j10 : SpanFeatureComponent (atomOwner ⟨12700,by decide⟩) 143 (⟨7923223,11059200,by decide,by decide⟩ : ℚ) (⟨63392149,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12700_valid endpointValue12701_valid endpointPass12700_10
theorem atomReplay12700 : Numerics.SpanFeatureBounds (atomOwner ⟨12700,by decide⟩) (atomSpan ⟨12700,by decide⟩) (atomLeft ⟨12700,by decide⟩) (atomRight ⟨12700,by decide⟩) := by
  have hs : atomSpan ⟨12700,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12700,by decide⟩ = (⟨7923223,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12700,by decide⟩ = (⟨63392149,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12700_0_0j0
  · exact n12700_0_0j1
  · exact n12700_0_0j2
  · exact n12700_0_0j3
  · exact n12700_0_0j4
  · exact n12700_0_0j5
  · exact n12700_0_0j6
  · exact n12700_0_0j7
  · exact n12700_0_0j8
  · exact n12700_0_0j9
  · exact n12700_0_0j10
private theorem n12701_0_0j0 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t0
private theorem n12701_0_0j1 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t1
private theorem n12701_0_0j2 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t2
private theorem n12701_0_0j3 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t3
private theorem n12701_0_0j5 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t5
private theorem n12701_0_0j6 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12701_0_0v (fun _ => activeSpan143) n12701_0_0t6
private theorem n12701_0_0j7 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t7
private theorem n12701_0_0j8 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t8
private theorem n12701_0_0j9 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12701_0_0v (by simp) n12701_0_0t9
private theorem n12701_0_0j4 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12701_valid endpointValue12702_valid endpointPass12701_4
private theorem n12701_0_0j10 : SpanFeatureComponent (atomOwner ⟨12701,by decide⟩) 143 (⟨63392149,88473600,by decide,by decide⟩ : ℚ) (⟨507162889,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12701_valid endpointValue12702_valid endpointPass12701_10
theorem atomReplay12701 : Numerics.SpanFeatureBounds (atomOwner ⟨12701,by decide⟩) (atomSpan ⟨12701,by decide⟩) (atomLeft ⟨12701,by decide⟩) (atomRight ⟨12701,by decide⟩) := by
  have hs : atomSpan ⟨12701,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12701,by decide⟩ = (⟨63392149,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12701,by decide⟩ = (⟨507162889,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12701_0_0j0
  · exact n12701_0_0j1
  · exact n12701_0_0j2
  · exact n12701_0_0j3
  · exact n12701_0_0j4
  · exact n12701_0_0j5
  · exact n12701_0_0j6
  · exact n12701_0_0j7
  · exact n12701_0_0j8
  · exact n12701_0_0j9
  · exact n12701_0_0j10
private theorem n12702_0_0j0 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t0
private theorem n12702_0_0j1 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t1
private theorem n12702_0_0j2 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t2
private theorem n12702_0_0j3 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t3
private theorem n12702_0_0j5 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t5
private theorem n12702_0_0j6 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12702_0_0v (fun _ => activeSpan143) n12702_0_0t6
private theorem n12702_0_0j7 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t7
private theorem n12702_0_0j8 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t8
private theorem n12702_0_0j9 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12702_0_0v (by simp) n12702_0_0t9
private theorem n12702_0_0j4 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12702_valid endpointValue12703_valid endpointPass12702_4
private theorem n12702_0_0j10 : SpanFeatureComponent (atomOwner ⟨12702,by decide⟩) 143 (⟨507162889,707788800,by decide,by decide⟩ : ℚ) (⟨36689,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12702_valid endpointValue12703_valid endpointPass12702_10
theorem atomReplay12702 : Numerics.SpanFeatureBounds (atomOwner ⟨12702,by decide⟩) (atomSpan ⟨12702,by decide⟩) (atomLeft ⟨12702,by decide⟩) (atomRight ⟨12702,by decide⟩) := by
  have hs : atomSpan ⟨12702,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12702,by decide⟩ = (⟨507162889,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12702,by decide⟩ = (⟨36689,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12702_0_0j0
  · exact n12702_0_0j1
  · exact n12702_0_0j2
  · exact n12702_0_0j3
  · exact n12702_0_0j4
  · exact n12702_0_0j5
  · exact n12702_0_0j6
  · exact n12702_0_0j7
  · exact n12702_0_0j8
  · exact n12702_0_0j9
  · exact n12702_0_0j10
private theorem n12703_0_0j0 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t0
private theorem n12703_0_0j1 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t1
private theorem n12703_0_0j2 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t2
private theorem n12703_0_0j3 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t3
private theorem n12703_0_0j5 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t5
private theorem n12703_0_0j6 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12703_0_0v (fun _ => activeSpan143) n12703_0_0t6
private theorem n12703_0_0j7 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t7
private theorem n12703_0_0j8 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t8
private theorem n12703_0_0j9 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12703_0_0v (by simp) n12703_0_0t9
private theorem n12703_0_0j4 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12703_valid endpointValue12704_valid endpointPass12703_4
private theorem n12703_0_0j10 : SpanFeatureComponent (atomOwner ⟨12703,by decide⟩) 143 (⟨36689,51200,by decide,by decide⟩ : ℚ) (⟨507214727,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12703_valid endpointValue12704_valid endpointPass12703_10
theorem atomReplay12703 : Numerics.SpanFeatureBounds (atomOwner ⟨12703,by decide⟩) (atomSpan ⟨12703,by decide⟩) (atomLeft ⟨12703,by decide⟩) (atomRight ⟨12703,by decide⟩) := by
  have hs : atomSpan ⟨12703,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12703,by decide⟩ = (⟨36689,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12703,by decide⟩ = (⟨507214727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12703_0_0j0
  · exact n12703_0_0j1
  · exact n12703_0_0j2
  · exact n12703_0_0j3
  · exact n12703_0_0j4
  · exact n12703_0_0j5
  · exact n12703_0_0j6
  · exact n12703_0_0j7
  · exact n12703_0_0j8
  · exact n12703_0_0j9
  · exact n12703_0_0j10

theorem replayPart396 : CoversIndices AtomReplayed 12672 12704 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12672 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12672
  · intro h
    exact atomReplay12673
  · intro h
    exact atomReplay12674
  · intro h
    exact atomReplay12675
  · intro h
    exact atomReplay12676
  · intro h
    exact atomReplay12677
  · intro h
    exact atomReplay12678
  · intro h
    exact atomReplay12679
  · intro h
    exact atomReplay12680
  · intro h
    exact atomReplay12681
  · intro h
    exact atomReplay12682
  · intro h
    exact atomReplay12683
  · intro h
    exact atomReplay12684
  · intro h
    exact atomReplay12685
  · intro h
    exact atomReplay12686
  · intro h
    exact atomReplay12687
  · intro h
    exact atomReplay12688
  · intro h
    exact atomReplay12689
  · intro h
    exact atomReplay12690
  · intro h
    exact atomReplay12691
  · intro h
    exact atomReplay12692
  · intro h
    exact atomReplay12693
  · intro h
    exact atomReplay12694
  · intro h
    exact atomReplay12695
  · intro h
    exact atomReplay12696
  · intro h
    exact atomReplay12697
  · intro h
    exact atomReplay12698
  · intro h
    exact atomReplay12699
  · intro h
    exact atomReplay12700
  · intro h
    exact atomReplay12701
  · intro h
    exact atomReplay12702
  · intro h
    exact atomReplay12703
end Frankl.CertificateFeature
