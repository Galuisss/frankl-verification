import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part404
import Frankl.CertificateFeatureReplay.Part402
import Frankl.CertificateActiveSets.Part036
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part020
import Frankl.CertificateDerivativeRegions.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12928_0_0j0 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t0
private theorem n12928_0_0j1 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t1
private theorem n12928_0_0j2 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t2
private theorem n12928_0_0j3 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t3
private theorem n12928_0_0j5 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t5
private theorem n12928_0_0j6 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12928_0_0v (fun _ => activeSpan145) n12928_0_0t6
private theorem n12928_0_0j7 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t7
private theorem n12928_0_0j8 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t8
private theorem n12928_0_0j9 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12928_0_0v (by simp) n12928_0_0t9
private theorem n12928_0_0j4 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12928_valid endpointValue12929_valid endpointPass12928_4
private theorem n12928_0_0j10 : SpanFeatureComponent (atomOwner ⟨12928,by decide⟩) 145 (⟨8037053,11059200,by decide,by decide⟩ : ℚ) (⟨25121,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12928_valid endpointValue12929_valid endpointPass12928_10
theorem atomReplay12928 : Numerics.SpanFeatureBounds (atomOwner ⟨12928,by decide⟩) (atomSpan ⟨12928,by decide⟩) (atomLeft ⟨12928,by decide⟩) (atomRight ⟨12928,by decide⟩) := by
  have hs : atomSpan ⟨12928,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12928,by decide⟩ = (⟨8037053,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12928,by decide⟩ = (⟨25121,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12928_0_0j0
  · exact n12928_0_0j1
  · exact n12928_0_0j2
  · exact n12928_0_0j3
  · exact n12928_0_0j4
  · exact n12928_0_0j5
  · exact n12928_0_0j6
  · exact n12928_0_0j7
  · exact n12928_0_0j8
  · exact n12928_0_0j9
  · exact n12928_0_0j10
private theorem n12929_0_0j0 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t0
private theorem n12929_0_0j1 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t1
private theorem n12929_0_0j2 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t2
private theorem n12929_0_0j3 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t3
private theorem n12929_0_0j5 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t5
private theorem n12929_0_0j6 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12929_0_0v (fun _ => activeSpan145) n12929_0_0t6
private theorem n12929_0_0j7 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t7
private theorem n12929_0_0j8 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t8
private theorem n12929_0_0j9 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12929_0_0v (by simp) n12929_0_0t9
private theorem n12929_0_0j4 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12929_valid endpointValue12930_valid endpointPass12929_4
private theorem n12929_0_0j10 : SpanFeatureComponent (atomOwner ⟨12929,by decide⟩) 145 (⟨25121,34560,by decide,by decide⟩ : ℚ) (⟨297793,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12929_valid endpointValue12930_valid endpointPass12929_10
theorem atomReplay12929 : Numerics.SpanFeatureBounds (atomOwner ⟨12929,by decide⟩) (atomSpan ⟨12929,by decide⟩) (atomLeft ⟨12929,by decide⟩) (atomRight ⟨12929,by decide⟩) := by
  have hs : atomSpan ⟨12929,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12929,by decide⟩ = (⟨25121,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12929,by decide⟩ = (⟨297793,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12929_0_0j0
  · exact n12929_0_0j1
  · exact n12929_0_0j2
  · exact n12929_0_0j3
  · exact n12929_0_0j4
  · exact n12929_0_0j5
  · exact n12929_0_0j6
  · exact n12929_0_0j7
  · exact n12929_0_0j8
  · exact n12929_0_0j9
  · exact n12929_0_0j10
private theorem n12930_0_0j0 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t0
private theorem n12930_0_0j1 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t1
private theorem n12930_0_0j2 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t2
private theorem n12930_0_0j3 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t3
private theorem n12930_0_0j5 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t5
private theorem n12930_0_0j6 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12930_0_0v (fun _ => activeSpan145) n12930_0_0t6
private theorem n12930_0_0j7 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t7
private theorem n12930_0_0j8 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t8
private theorem n12930_0_0j9 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12930_0_0v (by simp) n12930_0_0t9
private theorem n12930_0_0j4 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12930_valid endpointValue12931_valid endpointPass12930_4
private theorem n12930_0_0j10 : SpanFeatureComponent (atomOwner ⟨12930,by decide⟩) 145 (⟨297793,409600,by decide,by decide⟩ : ℚ) (⟨201053,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12930_valid endpointValue12931_valid endpointPass12930_10
theorem atomReplay12930 : Numerics.SpanFeatureBounds (atomOwner ⟨12930,by decide⟩) (atomSpan ⟨12930,by decide⟩) (atomLeft ⟨12930,by decide⟩) (atomRight ⟨12930,by decide⟩) := by
  have hs : atomSpan ⟨12930,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12930,by decide⟩ = (⟨297793,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12930,by decide⟩ = (⟨201053,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12930_0_0j0
  · exact n12930_0_0j1
  · exact n12930_0_0j2
  · exact n12930_0_0j3
  · exact n12930_0_0j4
  · exact n12930_0_0j5
  · exact n12930_0_0j6
  · exact n12930_0_0j7
  · exact n12930_0_0j8
  · exact n12930_0_0j9
  · exact n12930_0_0j10
private theorem n12931_0_0j0 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t0
private theorem n12931_0_0j1 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t1
private theorem n12931_0_0j2 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t2
private theorem n12931_0_0j3 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t3
private theorem n12931_0_0j5 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t5
private theorem n12931_0_0j6 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12931_0_0v (fun _ => activeSpan145) n12931_0_0t6
private theorem n12931_0_0j7 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t7
private theorem n12931_0_0j8 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t8
private theorem n12931_0_0j9 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12931_0_0v (by simp) n12931_0_0t9
private theorem n12931_0_0j4 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12931_valid endpointValue12932_valid endpointPass12931_4
private theorem n12931_0_0j10 : SpanFeatureComponent (atomOwner ⟨12931,by decide⟩) 145 (⟨201053,276480,by decide,by decide⟩ : ℚ) (⟨8043841,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12931_valid endpointValue12932_valid endpointPass12931_10
theorem atomReplay12931 : Numerics.SpanFeatureBounds (atomOwner ⟨12931,by decide⟩) (atomSpan ⟨12931,by decide⟩) (atomLeft ⟨12931,by decide⟩) (atomRight ⟨12931,by decide⟩) := by
  have hs : atomSpan ⟨12931,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12931,by decide⟩ = (⟨201053,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12931,by decide⟩ = (⟨8043841,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12931_0_0j0
  · exact n12931_0_0j1
  · exact n12931_0_0j2
  · exact n12931_0_0j3
  · exact n12931_0_0j4
  · exact n12931_0_0j5
  · exact n12931_0_0j6
  · exact n12931_0_0j7
  · exact n12931_0_0j8
  · exact n12931_0_0j9
  · exact n12931_0_0j10
private theorem n12932_0_0j0 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t0
private theorem n12932_0_0j1 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t1
private theorem n12932_0_0j2 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t2
private theorem n12932_0_0j3 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t3
private theorem n12932_0_0j5 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t5
private theorem n12932_0_0j6 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12932_0_0v (fun _ => activeSpan145) n12932_0_0t6
private theorem n12932_0_0j7 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t7
private theorem n12932_0_0j8 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t8
private theorem n12932_0_0j9 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12932_0_0v (by simp) n12932_0_0t9
private theorem n12932_0_0j4 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12932_valid endpointValue12933_valid endpointPass12932_4
private theorem n12932_0_0j10 : SpanFeatureComponent (atomOwner ⟨12932,by decide⟩) 145 (⟨8043841,11059200,by decide,by decide⟩ : ℚ) (⟨291,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12932_valid endpointValue12933_valid endpointPass12932_10
theorem atomReplay12932 : Numerics.SpanFeatureBounds (atomOwner ⟨12932,by decide⟩) (atomSpan ⟨12932,by decide⟩) (atomLeft ⟨12932,by decide⟩) (atomRight ⟨12932,by decide⟩) := by
  have hs : atomSpan ⟨12932,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12932,by decide⟩ = (⟨8043841,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12932,by decide⟩ = (⟨291,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12932_0_0j0
  · exact n12932_0_0j1
  · exact n12932_0_0j2
  · exact n12932_0_0j3
  · exact n12932_0_0j4
  · exact n12932_0_0j5
  · exact n12932_0_0j6
  · exact n12932_0_0j7
  · exact n12932_0_0j8
  · exact n12932_0_0j9
  · exact n12932_0_0j10
private theorem n12933_0_0j0 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t0
private theorem n12933_0_0j1 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t1
private theorem n12933_0_0j2 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t2
private theorem n12933_0_0j3 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t3
private theorem n12933_0_0j5 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t5
private theorem n12933_0_0j6 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12933_0_0v (fun _ => activeSpan145) n12933_0_0t6
private theorem n12933_0_0j7 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t7
private theorem n12933_0_0j8 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t8
private theorem n12933_0_0j9 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12933_0_0v (by simp) n12933_0_0t9
private theorem n12933_0_0j4 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12933_valid endpointValue12934_valid endpointPass12933_4
private theorem n12933_0_0j10 : SpanFeatureComponent (atomOwner ⟨12933,by decide⟩) 145 (⟨291,400,by decide,by decide⟩ : ℚ) (⟨1609459,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12933_valid endpointValue12934_valid endpointPass12933_10
theorem atomReplay12933 : Numerics.SpanFeatureBounds (atomOwner ⟨12933,by decide⟩) (atomSpan ⟨12933,by decide⟩) (atomLeft ⟨12933,by decide⟩) (atomRight ⟨12933,by decide⟩) := by
  have hs : atomSpan ⟨12933,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12933,by decide⟩ = (⟨291,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12933,by decide⟩ = (⟨1609459,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12933_0_0j0
  · exact n12933_0_0j1
  · exact n12933_0_0j2
  · exact n12933_0_0j3
  · exact n12933_0_0j4
  · exact n12933_0_0j5
  · exact n12933_0_0j6
  · exact n12933_0_0j7
  · exact n12933_0_0j8
  · exact n12933_0_0j9
  · exact n12933_0_0j10
private theorem n12934_0_0j0 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t0
private theorem n12934_0_0j1 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t1
private theorem n12934_0_0j2 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t2
private theorem n12934_0_0j3 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t3
private theorem n12934_0_0j5 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t5
private theorem n12934_0_0j6 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12934_0_0v (fun _ => activeSpan145) n12934_0_0t6
private theorem n12934_0_0j7 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t7
private theorem n12934_0_0j8 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t8
private theorem n12934_0_0j9 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12934_0_0v (by simp) n12934_0_0t9
private theorem n12934_0_0j4 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12934_valid endpointValue12935_valid endpointPass12934_4
private theorem n12934_0_0j10 : SpanFeatureComponent (atomOwner ⟨12934,by decide⟩) 145 (⟨1609459,2211840,by decide,by decide⟩ : ℚ) (⟨1006127,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12934_valid endpointValue12935_valid endpointPass12934_10
theorem atomReplay12934 : Numerics.SpanFeatureBounds (atomOwner ⟨12934,by decide⟩) (atomSpan ⟨12934,by decide⟩) (atomLeft ⟨12934,by decide⟩) (atomRight ⟨12934,by decide⟩) := by
  have hs : atomSpan ⟨12934,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12934,by decide⟩ = (⟨1609459,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12934,by decide⟩ = (⟨1006127,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12934_0_0j0
  · exact n12934_0_0j1
  · exact n12934_0_0j2
  · exact n12934_0_0j3
  · exact n12934_0_0j4
  · exact n12934_0_0j5
  · exact n12934_0_0j6
  · exact n12934_0_0j7
  · exact n12934_0_0j8
  · exact n12934_0_0j9
  · exact n12934_0_0j10
private theorem n12935_0_0j0 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t0
private theorem n12935_0_0j1 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t1
private theorem n12935_0_0j2 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t2
private theorem n12935_0_0j3 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t3
private theorem n12935_0_0j5 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t5
private theorem n12935_0_0j6 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12935_0_0v (fun _ => activeSpan145) n12935_0_0t6
private theorem n12935_0_0j7 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t7
private theorem n12935_0_0j8 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t8
private theorem n12935_0_0j9 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12935_0_0v (by simp) n12935_0_0t9
private theorem n12935_0_0j4 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12935_valid endpointValue12936_valid endpointPass12935_4
private theorem n12935_0_0j10 : SpanFeatureComponent (atomOwner ⟨12935,by decide⟩) 145 (⟨1006127,1382400,by decide,by decide⟩ : ℚ) (⟨11927,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12935_valid endpointValue12936_valid endpointPass12935_10
theorem atomReplay12935 : Numerics.SpanFeatureBounds (atomOwner ⟨12935,by decide⟩) (atomSpan ⟨12935,by decide⟩) (atomLeft ⟨12935,by decide⟩) (atomRight ⟨12935,by decide⟩) := by
  have hs : atomSpan ⟨12935,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12935,by decide⟩ = (⟨1006127,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12935,by decide⟩ = (⟨11927,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12935_0_0j0
  · exact n12935_0_0j1
  · exact n12935_0_0j2
  · exact n12935_0_0j3
  · exact n12935_0_0j4
  · exact n12935_0_0j5
  · exact n12935_0_0j6
  · exact n12935_0_0j7
  · exact n12935_0_0j8
  · exact n12935_0_0j9
  · exact n12935_0_0j10
private theorem n12936_0_0j0 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t0
private theorem n12936_0_0j1 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t1
private theorem n12936_0_0j2 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t2
private theorem n12936_0_0j3 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t3
private theorem n12936_0_0j5 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t5
private theorem n12936_0_0j6 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12936_0_0v (fun _ => activeSpan145) n12936_0_0t6
private theorem n12936_0_0j7 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t7
private theorem n12936_0_0j8 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t8
private theorem n12936_0_0j9 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12936_0_0v (by simp) n12936_0_0t9
private theorem n12936_0_0j4 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12936_valid endpointValue12937_valid endpointPass12936_4
private theorem n12936_0_0j10 : SpanFeatureComponent (atomOwner ⟨12936,by decide⟩) 145 (⟨11927,16384,by decide,by decide⟩ : ℚ) (⟨125819,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12936_valid endpointValue12937_valid endpointPass12936_10
theorem atomReplay12936 : Numerics.SpanFeatureBounds (atomOwner ⟨12936,by decide⟩) (atomSpan ⟨12936,by decide⟩) (atomLeft ⟨12936,by decide⟩) (atomRight ⟨12936,by decide⟩) := by
  have hs : atomSpan ⟨12936,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12936,by decide⟩ = (⟨11927,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12936,by decide⟩ = (⟨125819,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12936_0_0j0
  · exact n12936_0_0j1
  · exact n12936_0_0j2
  · exact n12936_0_0j3
  · exact n12936_0_0j4
  · exact n12936_0_0j5
  · exact n12936_0_0j6
  · exact n12936_0_0j7
  · exact n12936_0_0j8
  · exact n12936_0_0j9
  · exact n12936_0_0j10
private theorem n12937_0_0j0 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t0
private theorem n12937_0_0j1 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t1
private theorem n12937_0_0j2 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t2
private theorem n12937_0_0j3 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t3
private theorem n12937_0_0j5 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t5
private theorem n12937_0_0j6 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12937_0_0v (fun _ => activeSpan145) n12937_0_0t6
private theorem n12937_0_0j7 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t7
private theorem n12937_0_0j8 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t8
private theorem n12937_0_0j9 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12937_0_0v (by simp) n12937_0_0t9
private theorem n12937_0_0j4 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12937_valid endpointValue12938_valid endpointPass12937_4
private theorem n12937_0_0j10 : SpanFeatureComponent (atomOwner ⟨12937,by decide⟩) 145 (⟨125819,172800,by decide,by decide⟩ : ℚ) (⟨8054083,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12937_valid endpointValue12938_valid endpointPass12937_10
theorem atomReplay12937 : Numerics.SpanFeatureBounds (atomOwner ⟨12937,by decide⟩) (atomSpan ⟨12937,by decide⟩) (atomLeft ⟨12937,by decide⟩) (atomRight ⟨12937,by decide⟩) := by
  have hs : atomSpan ⟨12937,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12937,by decide⟩ = (⟨125819,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12937,by decide⟩ = (⟨8054083,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12937_0_0j0
  · exact n12937_0_0j1
  · exact n12937_0_0j2
  · exact n12937_0_0j3
  · exact n12937_0_0j4
  · exact n12937_0_0j5
  · exact n12937_0_0j6
  · exact n12937_0_0j7
  · exact n12937_0_0j8
  · exact n12937_0_0j9
  · exact n12937_0_0j10
private theorem n12938_0_0j0 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t0
private theorem n12938_0_0j1 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t1
private theorem n12938_0_0j2 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t2
private theorem n12938_0_0j3 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t3
private theorem n12938_0_0j5 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t5
private theorem n12938_0_0j6 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12938_0_0v (fun _ => activeSpan145) n12938_0_0t6
private theorem n12938_0_0j7 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t7
private theorem n12938_0_0j8 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t8
private theorem n12938_0_0j9 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12938_0_0v (by simp) n12938_0_0t9
private theorem n12938_0_0j4 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12938_valid endpointValue12939_valid endpointPass12938_4
private theorem n12938_0_0j10 : SpanFeatureComponent (atomOwner ⟨12938,by decide⟩) 145 (⟨8054083,11059200,by decide,by decide⟩ : ℚ) (⟨7459,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12938_valid endpointValue12939_valid endpointPass12938_10
theorem atomReplay12938 : Numerics.SpanFeatureBounds (atomOwner ⟨12938,by decide⟩) (atomSpan ⟨12938,by decide⟩) (atomLeft ⟨12938,by decide⟩) (atomRight ⟨12938,by decide⟩) := by
  have hs : atomSpan ⟨12938,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12938,by decide⟩ = (⟨8054083,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12938,by decide⟩ = (⟨7459,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12938_0_0j0
  · exact n12938_0_0j1
  · exact n12938_0_0j2
  · exact n12938_0_0j3
  · exact n12938_0_0j4
  · exact n12938_0_0j5
  · exact n12938_0_0j6
  · exact n12938_0_0j7
  · exact n12938_0_0j8
  · exact n12938_0_0j9
  · exact n12938_0_0j10
private theorem n12939_0_0j0 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t0
private theorem n12939_0_0j1 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t1
private theorem n12939_0_0j2 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t2
private theorem n12939_0_0j3 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t3
private theorem n12939_0_0j5 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t5
private theorem n12939_0_0j6 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12939_0_0v (fun _ => activeSpan145) n12939_0_0t6
private theorem n12939_0_0j7 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t7
private theorem n12939_0_0j8 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t8
private theorem n12939_0_0j9 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12939_0_0v (by simp) n12939_0_0t9
private theorem n12939_0_0j4 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12939_valid endpointValue12940_valid endpointPass12939_4
private theorem n12939_0_0j10 : SpanFeatureComponent (atomOwner ⟨12939,by decide⟩) 145 (⟨7459,10240,by decide,by decide⟩ : ℚ) (⟨8057321,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12939_valid endpointValue12940_valid endpointPass12939_10
theorem atomReplay12939 : Numerics.SpanFeatureBounds (atomOwner ⟨12939,by decide⟩) (atomSpan ⟨12939,by decide⟩) (atomLeft ⟨12939,by decide⟩) (atomRight ⟨12939,by decide⟩) := by
  have hs : atomSpan ⟨12939,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12939,by decide⟩ = (⟨7459,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12939,by decide⟩ = (⟨8057321,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12939_0_0j0
  · exact n12939_0_0j1
  · exact n12939_0_0j2
  · exact n12939_0_0j3
  · exact n12939_0_0j4
  · exact n12939_0_0j5
  · exact n12939_0_0j6
  · exact n12939_0_0j7
  · exact n12939_0_0j8
  · exact n12939_0_0j9
  · exact n12939_0_0j10
private theorem n12940_0_0j0 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t0
private theorem n12940_0_0j1 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t1
private theorem n12940_0_0j2 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t2
private theorem n12940_0_0j3 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t3
private theorem n12940_0_0j5 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t5
private theorem n12940_0_0j6 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12940_0_0v (fun _ => activeSpan145) n12940_0_0t6
private theorem n12940_0_0j7 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t7
private theorem n12940_0_0j8 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t8
private theorem n12940_0_0j9 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12940_0_0v (by simp) n12940_0_0t9
private theorem n12940_0_0j4 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12940_valid endpointValue12941_valid endpointPass12940_4
private theorem n12940_0_0j10 : SpanFeatureComponent (atomOwner ⟨12940,by decide⟩) 145 (⟨8057321,11059200,by decide,by decide⟩ : ℚ) (⟨787,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12940_valid endpointValue12941_valid endpointPass12940_10
theorem atomReplay12940 : Numerics.SpanFeatureBounds (atomOwner ⟨12940,by decide⟩) (atomSpan ⟨12940,by decide⟩) (atomLeft ⟨12940,by decide⟩) (atomRight ⟨12940,by decide⟩) := by
  have hs : atomSpan ⟨12940,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12940,by decide⟩ = (⟨8057321,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12940,by decide⟩ = (⟨787,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12940_0_0j0
  · exact n12940_0_0j1
  · exact n12940_0_0j2
  · exact n12940_0_0j3
  · exact n12940_0_0j4
  · exact n12940_0_0j5
  · exact n12940_0_0j6
  · exact n12940_0_0j7
  · exact n12940_0_0j8
  · exact n12940_0_0j9
  · exact n12940_0_0j10
private theorem n12941_0_0j0 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t0
private theorem n12941_0_0j1 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t1
private theorem n12941_0_0j2 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t2
private theorem n12941_0_0j3 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t3
private theorem n12941_0_0j5 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t5
private theorem n12941_0_0j6 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12941_0_0v (fun _ => activeSpan145) n12941_0_0t6
private theorem n12941_0_0j7 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t7
private theorem n12941_0_0j8 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t8
private theorem n12941_0_0j9 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12941_0_0v (by simp) n12941_0_0t9
private theorem n12941_0_0j4 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12941_valid endpointValue12942_valid endpointPass12941_4
private theorem n12941_0_0j10 : SpanFeatureComponent (atomOwner ⟨12941,by decide⟩) 145 (⟨787,1080,by decide,by decide⟩ : ℚ) (⟨1007731,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12941_valid endpointValue12942_valid endpointPass12941_10
theorem atomReplay12941 : Numerics.SpanFeatureBounds (atomOwner ⟨12941,by decide⟩) (atomSpan ⟨12941,by decide⟩) (atomLeft ⟨12941,by decide⟩) (atomRight ⟨12941,by decide⟩) := by
  have hs : atomSpan ⟨12941,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12941,by decide⟩ = (⟨787,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12941,by decide⟩ = (⟨1007731,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12941_0_0j0
  · exact n12941_0_0j1
  · exact n12941_0_0j2
  · exact n12941_0_0j3
  · exact n12941_0_0j4
  · exact n12941_0_0j5
  · exact n12941_0_0j6
  · exact n12941_0_0j7
  · exact n12941_0_0j8
  · exact n12941_0_0j9
  · exact n12941_0_0j10
private theorem n12942_0_0j0 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t0
private theorem n12942_0_0j1 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t1
private theorem n12942_0_0j2 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t2
private theorem n12942_0_0j3 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t3
private theorem n12942_0_0j5 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t5
private theorem n12942_0_0j6 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12942_0_0v (fun _ => activeSpan145) n12942_0_0t6
private theorem n12942_0_0j7 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t7
private theorem n12942_0_0j8 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t8
private theorem n12942_0_0j9 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12942_0_0v (by simp) n12942_0_0t9
private theorem n12942_0_0j4 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12942_valid endpointValue12943_valid endpointPass12942_4
private theorem n12942_0_0j10 : SpanFeatureComponent (atomOwner ⟨12942,by decide⟩) 145 (⟨1007731,1382400,by decide,by decide⟩ : ℚ) (⟨4667,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12942_valid endpointValue12943_valid endpointPass12942_10
theorem atomReplay12942 : Numerics.SpanFeatureBounds (atomOwner ⟨12942,by decide⟩) (atomSpan ⟨12942,by decide⟩) (atomLeft ⟨12942,by decide⟩) (atomRight ⟨12942,by decide⟩) := by
  have hs : atomSpan ⟨12942,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12942,by decide⟩ = (⟨1007731,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12942,by decide⟩ = (⟨4667,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12942_0_0j0
  · exact n12942_0_0j1
  · exact n12942_0_0j2
  · exact n12942_0_0j3
  · exact n12942_0_0j4
  · exact n12942_0_0j5
  · exact n12942_0_0j6
  · exact n12942_0_0j7
  · exact n12942_0_0j8
  · exact n12942_0_0j9
  · exact n12942_0_0j10
private theorem n12943_0_0j0 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t0
private theorem n12943_0_0j1 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t1
private theorem n12943_0_0j2 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t2
private theorem n12943_0_0j3 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t3
private theorem n12943_0_0j5 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t5
private theorem n12943_0_0j6 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12943_0_0v (fun _ => activeSpan145) n12943_0_0t6
private theorem n12943_0_0j7 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t7
private theorem n12943_0_0j8 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t8
private theorem n12943_0_0j9 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12943_0_0v (by simp) n12943_0_0t9
private theorem n12943_0_0j4 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12943_valid endpointValue12944_valid endpointPass12943_4
private theorem n12943_0_0j10 : SpanFeatureComponent (atomOwner ⟨12943,by decide⟩) 145 (⟨4667,6400,by decide,by decide⟩ : ℚ) (⟨1008377,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12943_valid endpointValue12944_valid endpointPass12943_10
theorem atomReplay12943 : Numerics.SpanFeatureBounds (atomOwner ⟨12943,by decide⟩) (atomSpan ⟨12943,by decide⟩) (atomLeft ⟨12943,by decide⟩) (atomRight ⟨12943,by decide⟩) := by
  have hs : atomSpan ⟨12943,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12943,by decide⟩ = (⟨4667,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12943,by decide⟩ = (⟨1008377,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12943_0_0j0
  · exact n12943_0_0j1
  · exact n12943_0_0j2
  · exact n12943_0_0j3
  · exact n12943_0_0j4
  · exact n12943_0_0j5
  · exact n12943_0_0j6
  · exact n12943_0_0j7
  · exact n12943_0_0j8
  · exact n12943_0_0j9
  · exact n12943_0_0j10
private theorem n12944_0_0j0 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t0
private theorem n12944_0_0j1 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t1
private theorem n12944_0_0j2 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t2
private theorem n12944_0_0j3 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t3
private theorem n12944_0_0j5 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t5
private theorem n12944_0_0j6 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12944_0_0v (fun _ => activeSpan145) n12944_0_0t6
private theorem n12944_0_0j7 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t7
private theorem n12944_0_0j8 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t8
private theorem n12944_0_0j9 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12944_0_0v (by simp) n12944_0_0t9
private theorem n12944_0_0j4 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12944_valid endpointValue12945_valid endpointPass12944_4
private theorem n12944_0_0j10 : SpanFeatureComponent (atomOwner ⟨12944,by decide⟩) 145 (⟨1008377,1382400,by decide,by decide⟩ : ℚ) (⟨197,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12944_valid endpointValue12945_valid endpointPass12944_10
theorem atomReplay12944 : Numerics.SpanFeatureBounds (atomOwner ⟨12944,by decide⟩) (atomSpan ⟨12944,by decide⟩) (atomLeft ⟨12944,by decide⟩) (atomRight ⟨12944,by decide⟩) := by
  have hs : atomSpan ⟨12944,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12944,by decide⟩ = (⟨1008377,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12944,by decide⟩ = (⟨197,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12944_0_0j0
  · exact n12944_0_0j1
  · exact n12944_0_0j2
  · exact n12944_0_0j3
  · exact n12944_0_0j4
  · exact n12944_0_0j5
  · exact n12944_0_0j6
  · exact n12944_0_0j7
  · exact n12944_0_0j8
  · exact n12944_0_0j9
  · exact n12944_0_0j10
private theorem n12945_0_0j0 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t0
private theorem n12945_0_0j1 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t1
private theorem n12945_0_0j2 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t2
private theorem n12945_0_0j3 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t3
private theorem n12945_0_0j5 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t5
private theorem n12945_0_0j6 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12945_0_0v (fun _ => activeSpan145) n12945_0_0t6
private theorem n12945_0_0j7 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t7
private theorem n12945_0_0j8 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t8
private theorem n12945_0_0j9 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12945_0_0v (by simp) n12945_0_0t9
private theorem n12945_0_0j4 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12945_valid endpointValue12946_valid endpointPass12945_4
private theorem n12945_0_0j10 : SpanFeatureComponent (atomOwner ⟨12945,by decide⟩) 145 (⟨197,270,by decide,by decide⟩ : ℚ) (⟨126127,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12945_valid endpointValue12946_valid endpointPass12945_10
theorem atomReplay12945 : Numerics.SpanFeatureBounds (atomOwner ⟨12945,by decide⟩) (atomSpan ⟨12945,by decide⟩) (atomLeft ⟨12945,by decide⟩) (atomRight ⟨12945,by decide⟩) := by
  have hs : atomSpan ⟨12945,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12945,by decide⟩ = (⟨197,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12945,by decide⟩ = (⟨126127,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12945_0_0j0
  · exact n12945_0_0j1
  · exact n12945_0_0j2
  · exact n12945_0_0j3
  · exact n12945_0_0j4
  · exact n12945_0_0j5
  · exact n12945_0_0j6
  · exact n12945_0_0j7
  · exact n12945_0_0j8
  · exact n12945_0_0j9
  · exact n12945_0_0j10
private theorem n12946_0_0j0 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_0_0v (by simp) n12946_0_0t0
private theorem n12946_0_0j1 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_0_0v (by simp) n12946_0_0t1
private theorem n12946_0_0j2 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_0_0v (by simp) n12946_0_0t2
private theorem n12946_0_0j3 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_0_0v (by simp) n12946_0_0t3
private theorem n12946_0_0j6 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12946_0_0v (fun _ => activeSpan145) n12946_0_0t6
private theorem n12946_0_0j7 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_0_0v (by simp) n12946_0_0t7
private theorem n12946_0_0j8 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_0_0v (by simp) n12946_0_0t8
private theorem n12946_0_0j9 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_0_0v (by simp) n12946_0_0t9
private theorem n12946_1_0j5 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨1009117,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_1_0v (by simp) n12946_1_0t5
private theorem n12946_1_1j5 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨1009117,1382400,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12946_1_1v (by simp) n12946_1_1t5
private theorem n12946_0_0j5 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12946_1_0j5 n12946_1_1j5
private theorem n12946_0_0j4 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12946_valid endpointValue12947_valid endpointPass12946_4
private theorem n12946_0_0j10 : SpanFeatureComponent (atomOwner ⟨12946,by decide⟩) 145 (⟨126127,172800,by decide,by decide⟩ : ℚ) (⟨73,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12946_valid endpointValue12947_valid endpointPass12946_10
theorem atomReplay12946 : Numerics.SpanFeatureBounds (atomOwner ⟨12946,by decide⟩) (atomSpan ⟨12946,by decide⟩) (atomLeft ⟨12946,by decide⟩) (atomRight ⟨12946,by decide⟩) := by
  have hs : atomSpan ⟨12946,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12946,by decide⟩ = (⟨126127,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12946,by decide⟩ = (⟨73,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12946_0_0j0
  · exact n12946_0_0j1
  · exact n12946_0_0j2
  · exact n12946_0_0j3
  · exact n12946_0_0j4
  · exact n12946_0_0j5
  · exact n12946_0_0j6
  · exact n12946_0_0j7
  · exact n12946_0_0j8
  · exact n12946_0_0j9
  · exact n12946_0_0j10
private theorem n12947_0_0j0 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t0
private theorem n12947_0_0j1 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t1
private theorem n12947_0_0j2 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t2
private theorem n12947_0_0j3 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t3
private theorem n12947_0_0j5 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t5
private theorem n12947_0_0j6 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12947_0_0v (fun _ => activeSpan146) n12947_0_0t6
private theorem n12947_0_0j7 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t7
private theorem n12947_0_0j8 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t8
private theorem n12947_0_0j9 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12947_0_0v (by simp) n12947_0_0t9
private theorem n12947_0_0j4 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12947_valid endpointValue12948_valid endpointPass12947_4
private theorem n12947_0_0j10 : SpanFeatureComponent (atomOwner ⟨12947,by decide⟩) 146 (⟨73,100,by decide,by decide⟩ : ℚ) (⟨126161,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12947_valid endpointValue12948_valid endpointPass12947_10
theorem atomReplay12947 : Numerics.SpanFeatureBounds (atomOwner ⟨12947,by decide⟩) (atomSpan ⟨12947,by decide⟩) (atomLeft ⟨12947,by decide⟩) (atomRight ⟨12947,by decide⟩) := by
  have hs : atomSpan ⟨12947,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12947,by decide⟩ = (⟨73,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12947,by decide⟩ = (⟨126161,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12947_0_0j0
  · exact n12947_0_0j1
  · exact n12947_0_0j2
  · exact n12947_0_0j3
  · exact n12947_0_0j4
  · exact n12947_0_0j5
  · exact n12947_0_0j6
  · exact n12947_0_0j7
  · exact n12947_0_0j8
  · exact n12947_0_0j9
  · exact n12947_0_0j10
private theorem n12948_0_0j0 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t0
private theorem n12948_0_0j1 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t1
private theorem n12948_0_0j2 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t2
private theorem n12948_0_0j3 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t3
private theorem n12948_0_0j5 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t5
private theorem n12948_0_0j6 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12948_0_0v (fun _ => activeSpan146) n12948_0_0t6
private theorem n12948_0_0j7 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t7
private theorem n12948_0_0j8 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t8
private theorem n12948_0_0j9 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12948_0_0v (by simp) n12948_0_0t9
private theorem n12948_0_0j4 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12948_valid endpointValue12949_valid endpointPass12948_4
private theorem n12948_0_0j10 : SpanFeatureComponent (atomOwner ⟨12948,by decide⟩) 146 (⟨126161,172800,by decide,by decide⟩ : ℚ) (⟨493,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12948_valid endpointValue12949_valid endpointPass12948_10
theorem atomReplay12948 : Numerics.SpanFeatureBounds (atomOwner ⟨12948,by decide⟩) (atomSpan ⟨12948,by decide⟩) (atomLeft ⟨12948,by decide⟩) (atomRight ⟨12948,by decide⟩) := by
  have hs : atomSpan ⟨12948,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12948,by decide⟩ = (⟨126161,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12948,by decide⟩ = (⟨493,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12948_0_0j0
  · exact n12948_0_0j1
  · exact n12948_0_0j2
  · exact n12948_0_0j3
  · exact n12948_0_0j4
  · exact n12948_0_0j5
  · exact n12948_0_0j6
  · exact n12948_0_0j7
  · exact n12948_0_0j8
  · exact n12948_0_0j9
  · exact n12948_0_0j10
private theorem n12949_0_0j0 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t0
private theorem n12949_0_0j1 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t1
private theorem n12949_0_0j2 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t2
private theorem n12949_0_0j3 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t3
private theorem n12949_0_0j5 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t5
private theorem n12949_0_0j6 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12949_0_0v (fun _ => activeSpan146) n12949_0_0t6
private theorem n12949_0_0j7 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t7
private theorem n12949_0_0j8 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t8
private theorem n12949_0_0j9 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12949_0_0v (by simp) n12949_0_0t9
private theorem n12949_0_0j4 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12949_valid endpointValue12950_valid endpointPass12949_4
private theorem n12949_0_0j10 : SpanFeatureComponent (atomOwner ⟨12949,by decide⟩) 146 (⟨493,675,by decide,by decide⟩ : ℚ) (⟨1009927,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12949_valid endpointValue12950_valid endpointPass12949_10
theorem atomReplay12949 : Numerics.SpanFeatureBounds (atomOwner ⟨12949,by decide⟩) (atomSpan ⟨12949,by decide⟩) (atomLeft ⟨12949,by decide⟩) (atomRight ⟨12949,by decide⟩) := by
  have hs : atomSpan ⟨12949,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12949,by decide⟩ = (⟨493,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12949,by decide⟩ = (⟨1009927,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12949_0_0j0
  · exact n12949_0_0j1
  · exact n12949_0_0j2
  · exact n12949_0_0j3
  · exact n12949_0_0j4
  · exact n12949_0_0j5
  · exact n12949_0_0j6
  · exact n12949_0_0j7
  · exact n12949_0_0j8
  · exact n12949_0_0j9
  · exact n12949_0_0j10
private theorem n12950_0_0j0 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t0
private theorem n12950_0_0j1 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t1
private theorem n12950_0_0j2 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t2
private theorem n12950_0_0j3 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t3
private theorem n12950_0_0j5 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t5
private theorem n12950_0_0j6 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12950_0_0v (fun _ => activeSpan146) n12950_0_0t6
private theorem n12950_0_0j7 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t7
private theorem n12950_0_0j8 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t8
private theorem n12950_0_0j9 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12950_0_0v (by simp) n12950_0_0t9
private theorem n12950_0_0j4 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12950_valid endpointValue12951_valid endpointPass12950_4
private theorem n12950_0_0j10 : SpanFeatureComponent (atomOwner ⟨12950,by decide⟩) 146 (⟨1009927,1382400,by decide,by decide⟩ : ℚ) (⟨4677,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12950_valid endpointValue12951_valid endpointPass12950_10
theorem atomReplay12950 : Numerics.SpanFeatureBounds (atomOwner ⟨12950,by decide⟩) (atomSpan ⟨12950,by decide⟩) (atomLeft ⟨12950,by decide⟩) (atomRight ⟨12950,by decide⟩) := by
  have hs : atomSpan ⟨12950,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12950,by decide⟩ = (⟨1009927,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12950,by decide⟩ = (⟨4677,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12950_0_0j0
  · exact n12950_0_0j1
  · exact n12950_0_0j2
  · exact n12950_0_0j3
  · exact n12950_0_0j4
  · exact n12950_0_0j5
  · exact n12950_0_0j6
  · exact n12950_0_0j7
  · exact n12950_0_0j8
  · exact n12950_0_0j9
  · exact n12950_0_0j10
private theorem n12951_0_0j0 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t0
private theorem n12951_0_0j1 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t1
private theorem n12951_0_0j2 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t2
private theorem n12951_0_0j3 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t3
private theorem n12951_0_0j5 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t5
private theorem n12951_0_0j6 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12951_0_0v (fun _ => activeSpan146) n12951_0_0t6
private theorem n12951_0_0j7 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t7
private theorem n12951_0_0j8 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t8
private theorem n12951_0_0j9 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12951_0_0v (by simp) n12951_0_0t9
private theorem n12951_0_0j4 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12951_valid endpointValue12952_valid endpointPass12951_4
private theorem n12951_0_0j10 : SpanFeatureComponent (atomOwner ⟨12951,by decide⟩) 146 (⟨4677,6400,by decide,by decide⟩ : ℚ) (⟨1010573,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12951_valid endpointValue12952_valid endpointPass12951_10
theorem atomReplay12951 : Numerics.SpanFeatureBounds (atomOwner ⟨12951,by decide⟩) (atomSpan ⟨12951,by decide⟩) (atomLeft ⟨12951,by decide⟩) (atomRight ⟨12951,by decide⟩) := by
  have hs : atomSpan ⟨12951,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12951,by decide⟩ = (⟨4677,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12951,by decide⟩ = (⟨1010573,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12951_0_0j0
  · exact n12951_0_0j1
  · exact n12951_0_0j2
  · exact n12951_0_0j3
  · exact n12951_0_0j4
  · exact n12951_0_0j5
  · exact n12951_0_0j6
  · exact n12951_0_0j7
  · exact n12951_0_0j8
  · exact n12951_0_0j9
  · exact n12951_0_0j10
private theorem n12952_0_0j0 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t0
private theorem n12952_0_0j1 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t1
private theorem n12952_0_0j2 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t2
private theorem n12952_0_0j3 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t3
private theorem n12952_0_0j5 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t5
private theorem n12952_0_0j6 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12952_0_0v (fun _ => activeSpan146) n12952_0_0t6
private theorem n12952_0_0j7 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t7
private theorem n12952_0_0j8 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t8
private theorem n12952_0_0j9 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12952_0_0v (by simp) n12952_0_0t9
private theorem n12952_0_0j4 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12952_valid endpointValue12953_valid endpointPass12952_4
private theorem n12952_0_0j10 : SpanFeatureComponent (atomOwner ⟨12952,by decide⟩) 146 (⟨1010573,1382400,by decide,by decide⟩ : ℚ) (⟨3949,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12952_valid endpointValue12953_valid endpointPass12952_10
theorem atomReplay12952 : Numerics.SpanFeatureBounds (atomOwner ⟨12952,by decide⟩) (atomSpan ⟨12952,by decide⟩) (atomLeft ⟨12952,by decide⟩) (atomRight ⟨12952,by decide⟩) := by
  have hs : atomSpan ⟨12952,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12952,by decide⟩ = (⟨1010573,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12952,by decide⟩ = (⟨3949,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12952_0_0j0
  · exact n12952_0_0j1
  · exact n12952_0_0j2
  · exact n12952_0_0j3
  · exact n12952_0_0j4
  · exact n12952_0_0j5
  · exact n12952_0_0j6
  · exact n12952_0_0j7
  · exact n12952_0_0j8
  · exact n12952_0_0j9
  · exact n12952_0_0j10
private theorem n12953_0_0j0 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t0
private theorem n12953_0_0j1 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t1
private theorem n12953_0_0j2 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t2
private theorem n12953_0_0j3 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t3
private theorem n12953_0_0j5 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t5
private theorem n12953_0_0j6 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12953_0_0v (fun _ => activeSpan146) n12953_0_0t6
private theorem n12953_0_0j7 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t7
private theorem n12953_0_0j8 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t8
private theorem n12953_0_0j9 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12953_0_0v (by simp) n12953_0_0t9
private theorem n12953_0_0j4 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12953_valid endpointValue12954_valid endpointPass12953_4
private theorem n12953_0_0j10 : SpanFeatureComponent (atomOwner ⟨12953,by decide⟩) 146 (⟨3949,5400,by decide,by decide⟩ : ℚ) (⟨37457,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12953_valid endpointValue12954_valid endpointPass12953_10
theorem atomReplay12953 : Numerics.SpanFeatureBounds (atomOwner ⟨12953,by decide⟩) (atomSpan ⟨12953,by decide⟩) (atomLeft ⟨12953,by decide⟩) (atomRight ⟨12953,by decide⟩) := by
  have hs : atomSpan ⟨12953,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12953,by decide⟩ = (⟨3949,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12953,by decide⟩ = (⟨37457,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12953_0_0j0
  · exact n12953_0_0j1
  · exact n12953_0_0j2
  · exact n12953_0_0j3
  · exact n12953_0_0j4
  · exact n12953_0_0j5
  · exact n12953_0_0j6
  · exact n12953_0_0j7
  · exact n12953_0_0j8
  · exact n12953_0_0j9
  · exact n12953_0_0j10
private theorem n12954_0_0j0 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t0
private theorem n12954_0_0j1 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t1
private theorem n12954_0_0j2 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t2
private theorem n12954_0_0j3 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t3
private theorem n12954_0_0j5 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t5
private theorem n12954_0_0j6 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12954_0_0v (fun _ => activeSpan146) n12954_0_0t6
private theorem n12954_0_0j7 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t7
private theorem n12954_0_0j8 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t8
private theorem n12954_0_0j9 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12954_0_0v (by simp) n12954_0_0t9
private theorem n12954_0_0j4 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12954_valid endpointValue12955_valid endpointPass12954_4
private theorem n12954_0_0j10 : SpanFeatureComponent (atomOwner ⟨12954,by decide⟩) 146 (⟨37457,51200,by decide,by decide⟩ : ℚ) (⟨126469,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12954_valid endpointValue12955_valid endpointPass12954_10
theorem atomReplay12954 : Numerics.SpanFeatureBounds (atomOwner ⟨12954,by decide⟩) (atomSpan ⟨12954,by decide⟩) (atomLeft ⟨12954,by decide⟩) (atomRight ⟨12954,by decide⟩) := by
  have hs : atomSpan ⟨12954,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12954,by decide⟩ = (⟨37457,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12954,by decide⟩ = (⟨126469,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12954_0_0j0
  · exact n12954_0_0j1
  · exact n12954_0_0j2
  · exact n12954_0_0j3
  · exact n12954_0_0j4
  · exact n12954_0_0j5
  · exact n12954_0_0j6
  · exact n12954_0_0j7
  · exact n12954_0_0j8
  · exact n12954_0_0j9
  · exact n12954_0_0j10
private theorem n12955_0_0j0 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t0
private theorem n12955_0_0j1 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t1
private theorem n12955_0_0j2 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t2
private theorem n12955_0_0j3 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t3
private theorem n12955_0_0j5 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t5
private theorem n12955_0_0j6 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12955_0_0v (fun _ => activeSpan146) n12955_0_0t6
private theorem n12955_0_0j7 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t7
private theorem n12955_0_0j8 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t8
private theorem n12955_0_0j9 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12955_0_0v (by simp) n12955_0_0t9
private theorem n12955_0_0j4 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12955_valid endpointValue12956_valid endpointPass12955_4
private theorem n12955_0_0j10 : SpanFeatureComponent (atomOwner ⟨12955,by decide⟩) 146 (⟨126469,172800,by decide,by decide⟩ : ℚ) (⟨1012177,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12955_valid endpointValue12956_valid endpointPass12955_10
theorem atomReplay12955 : Numerics.SpanFeatureBounds (atomOwner ⟨12955,by decide⟩) (atomSpan ⟨12955,by decide⟩) (atomLeft ⟨12955,by decide⟩) (atomRight ⟨12955,by decide⟩) := by
  have hs : atomSpan ⟨12955,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12955,by decide⟩ = (⟨126469,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12955,by decide⟩ = (⟨1012177,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12955_0_0j0
  · exact n12955_0_0j1
  · exact n12955_0_0j2
  · exact n12955_0_0j3
  · exact n12955_0_0j4
  · exact n12955_0_0j5
  · exact n12955_0_0j6
  · exact n12955_0_0j7
  · exact n12955_0_0j8
  · exact n12955_0_0j9
  · exact n12955_0_0j10
private theorem n12956_0_0j0 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t0
private theorem n12956_0_0j1 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t1
private theorem n12956_0_0j2 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t2
private theorem n12956_0_0j3 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t3
private theorem n12956_0_0j5 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t5
private theorem n12956_0_0j6 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12956_0_0v (fun _ => activeSpan146) n12956_0_0t6
private theorem n12956_0_0j7 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t7
private theorem n12956_0_0j8 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t8
private theorem n12956_0_0j9 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12956_0_0v (by simp) n12956_0_0t9
private theorem n12956_0_0j4 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12956_valid endpointValue12957_valid endpointPass12956_4
private theorem n12956_0_0j10 : SpanFeatureComponent (atomOwner ⟨12956,by decide⟩) 146 (⟨1012177,1382400,by decide,by decide⟩ : ℚ) (⟨293,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12956_valid endpointValue12957_valid endpointPass12956_10
theorem atomReplay12956 : Numerics.SpanFeatureBounds (atomOwner ⟨12956,by decide⟩) (atomSpan ⟨12956,by decide⟩) (atomLeft ⟨12956,by decide⟩) (atomRight ⟨12956,by decide⟩) := by
  have hs : atomSpan ⟨12956,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12956,by decide⟩ = (⟨1012177,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12956,by decide⟩ = (⟨293,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12956_0_0j0
  · exact n12956_0_0j1
  · exact n12956_0_0j2
  · exact n12956_0_0j3
  · exact n12956_0_0j4
  · exact n12956_0_0j5
  · exact n12956_0_0j6
  · exact n12956_0_0j7
  · exact n12956_0_0j8
  · exact n12956_0_0j9
  · exact n12956_0_0j10
private theorem n12957_0_0j0 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t0
private theorem n12957_0_0j1 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t1
private theorem n12957_0_0j2 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t2
private theorem n12957_0_0j3 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t3
private theorem n12957_0_0j5 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t5
private theorem n12957_0_0j6 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12957_0_0v (fun _ => activeSpan146) n12957_0_0t6
private theorem n12957_0_0j7 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t7
private theorem n12957_0_0j8 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t8
private theorem n12957_0_0j9 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12957_0_0v (by simp) n12957_0_0t9
private theorem n12957_0_0j4 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12957_valid endpointValue12958_valid endpointPass12957_4
private theorem n12957_0_0j10 : SpanFeatureComponent (atomOwner ⟨12957,by decide⟩) 146 (⟨293,400,by decide,by decide⟩ : ℚ) (⟨1013039,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12957_valid endpointValue12958_valid endpointPass12957_10
theorem atomReplay12957 : Numerics.SpanFeatureBounds (atomOwner ⟨12957,by decide⟩) (atomSpan ⟨12957,by decide⟩) (atomLeft ⟨12957,by decide⟩) (atomRight ⟨12957,by decide⟩) := by
  have hs : atomSpan ⟨12957,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12957,by decide⟩ = (⟨293,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12957,by decide⟩ = (⟨1013039,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12957_0_0j0
  · exact n12957_0_0j1
  · exact n12957_0_0j2
  · exact n12957_0_0j3
  · exact n12957_0_0j4
  · exact n12957_0_0j5
  · exact n12957_0_0j6
  · exact n12957_0_0j7
  · exact n12957_0_0j8
  · exact n12957_0_0j9
  · exact n12957_0_0j10
private theorem n12958_0_0j0 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t0
private theorem n12958_0_0j1 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t1
private theorem n12958_0_0j2 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t2
private theorem n12958_0_0j3 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t3
private theorem n12958_0_0j5 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t5
private theorem n12958_0_0j6 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12958_0_0v (fun _ => activeSpan146) n12958_0_0t6
private theorem n12958_0_0j7 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t7
private theorem n12958_0_0j8 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t8
private theorem n12958_0_0j9 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12958_0_0v (by simp) n12958_0_0t9
private theorem n12958_0_0j4 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12958_valid endpointValue12959_valid endpointPass12958_4
private theorem n12958_0_0j10 : SpanFeatureComponent (atomOwner ⟨12958,by decide⟩) 146 (⟨1013039,1382400,by decide,by decide⟩ : ℚ) (⟨126683,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12958_valid endpointValue12959_valid endpointPass12958_10
theorem atomReplay12958 : Numerics.SpanFeatureBounds (atomOwner ⟨12958,by decide⟩) (atomSpan ⟨12958,by decide⟩) (atomLeft ⟨12958,by decide⟩) (atomRight ⟨12958,by decide⟩) := by
  have hs : atomSpan ⟨12958,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12958,by decide⟩ = (⟨1013039,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12958,by decide⟩ = (⟨126683,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12958_0_0j0
  · exact n12958_0_0j1
  · exact n12958_0_0j2
  · exact n12958_0_0j3
  · exact n12958_0_0j4
  · exact n12958_0_0j5
  · exact n12958_0_0j6
  · exact n12958_0_0j7
  · exact n12958_0_0j8
  · exact n12958_0_0j9
  · exact n12958_0_0j10
private theorem n12959_0_0j0 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t0
private theorem n12959_0_0j1 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t1
private theorem n12959_0_0j2 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t2
private theorem n12959_0_0j3 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t3
private theorem n12959_0_0j5 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t5
private theorem n12959_0_0j6 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes146) n12959_0_0v (fun _ => activeSpan146) n12959_0_0t6
private theorem n12959_0_0j7 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t7
private theorem n12959_0_0j8 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t8
private theorem n12959_0_0j9 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12959_0_0v (by simp) n12959_0_0t9
private theorem n12959_0_0j4 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion161.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12959_valid endpointValue12960_valid endpointPass12959_4
private theorem n12959_0_0j10 : SpanFeatureComponent (atomOwner ⟨12959,by decide⟩) 146 (⟨126683,172800,by decide,by decide⟩ : ℚ) (⟨37551,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion314.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12959_valid endpointValue12960_valid endpointPass12959_10
theorem atomReplay12959 : Numerics.SpanFeatureBounds (atomOwner ⟨12959,by decide⟩) (atomSpan ⟨12959,by decide⟩) (atomLeft ⟨12959,by decide⟩) (atomRight ⟨12959,by decide⟩) := by
  have hs : atomSpan ⟨12959,by decide⟩ = 146 := by decide +kernel
  have hl : atomLeft ⟨12959,by decide⟩ = (⟨126683,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12959,by decide⟩ = (⟨37551,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12959_0_0j0
  · exact n12959_0_0j1
  · exact n12959_0_0j2
  · exact n12959_0_0j3
  · exact n12959_0_0j4
  · exact n12959_0_0j5
  · exact n12959_0_0j6
  · exact n12959_0_0j7
  · exact n12959_0_0j8
  · exact n12959_0_0j9
  · exact n12959_0_0j10

theorem replayPart404 : CoversIndices AtomReplayed 12928 12960 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12928 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12928
  · intro h
    exact atomReplay12929
  · intro h
    exact atomReplay12930
  · intro h
    exact atomReplay12931
  · intro h
    exact atomReplay12932
  · intro h
    exact atomReplay12933
  · intro h
    exact atomReplay12934
  · intro h
    exact atomReplay12935
  · intro h
    exact atomReplay12936
  · intro h
    exact atomReplay12937
  · intro h
    exact atomReplay12938
  · intro h
    exact atomReplay12939
  · intro h
    exact atomReplay12940
  · intro h
    exact atomReplay12941
  · intro h
    exact atomReplay12942
  · intro h
    exact atomReplay12943
  · intro h
    exact atomReplay12944
  · intro h
    exact atomReplay12945
  · intro h
    exact atomReplay12946
  · intro h
    exact atomReplay12947
  · intro h
    exact atomReplay12948
  · intro h
    exact atomReplay12949
  · intro h
    exact atomReplay12950
  · intro h
    exact atomReplay12951
  · intro h
    exact atomReplay12952
  · intro h
    exact atomReplay12953
  · intro h
    exact atomReplay12954
  · intro h
    exact atomReplay12955
  · intro h
    exact atomReplay12956
  · intro h
    exact atomReplay12957
  · intro h
    exact atomReplay12958
  · intro h
    exact atomReplay12959
end Frankl.CertificateFeature
