import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part378
import Frankl.CertificateFeatureReplay.Part376
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12096_0_0j0 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t0
private theorem n12096_0_0j1 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t1
private theorem n12096_0_0j2 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t2
private theorem n12096_0_0j3 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t3
private theorem n12096_0_0j5 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t5
private theorem n12096_0_0j6 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12096_0_0v (fun _ => activeSpan140) n12096_0_0t6
private theorem n12096_0_0j7 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t7
private theorem n12096_0_0j8 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t8
private theorem n12096_0_0j9 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12096_0_0v (by simp) n12096_0_0t9
private theorem n12096_0_0j4 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12096_valid endpointValue12097_valid endpointPass12096_4
private theorem n12096_0_0j10 : SpanFeatureComponent (atomOwner ⟨12096,by decide⟩) 140 (⟨29514743,41943040,by decide,by decide⟩ : ℚ) (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12096_valid endpointValue12097_valid endpointPass12096_10
theorem atomReplay12096 : Numerics.SpanFeatureBounds (atomOwner ⟨12096,by decide⟩) (atomSpan ⟨12096,by decide⟩) (atomLeft ⟨12096,by decide⟩) (atomRight ⟨12096,by decide⟩) := by
  have hs : atomSpan ⟨12096,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12096,by decide⟩ = (⟨29514743,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12096,by decide⟩ = (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12096_0_0j0
  · exact n12096_0_0j1
  · exact n12096_0_0j2
  · exact n12096_0_0j3
  · exact n12096_0_0j4
  · exact n12096_0_0j5
  · exact n12096_0_0j6
  · exact n12096_0_0j7
  · exact n12096_0_0j8
  · exact n12096_0_0j9
  · exact n12096_0_0j10
private theorem n12097_0_0j0 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t0
private theorem n12097_0_0j1 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t1
private theorem n12097_0_0j2 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t2
private theorem n12097_0_0j3 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t3
private theorem n12097_0_0j5 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t5
private theorem n12097_0_0j6 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12097_0_0v (fun _ => activeSpan140) n12097_0_0t6
private theorem n12097_0_0j7 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t7
private theorem n12097_0_0j8 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t8
private theorem n12097_0_0j9 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12097_0_0v (by simp) n12097_0_0t9
private theorem n12097_0_0j4 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12097_valid endpointValue12098_valid endpointPass12097_4
private theorem n12097_0_0j10 : SpanFeatureComponent (atomOwner ⟨12097,by decide⟩) 140 (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) (⟨19,27,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12097_valid endpointValue12098_valid endpointPass12097_10
theorem atomReplay12097 : Numerics.SpanFeatureBounds (atomOwner ⟨12097,by decide⟩) (atomSpan ⟨12097,by decide⟩) (atomLeft ⟨12097,by decide⟩) (atomRight ⟨12097,by decide⟩) := by
  have hs : atomSpan ⟨12097,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12097,by decide⟩ = (⟨31876316801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12097,by decide⟩ = (⟨19,27,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12097_0_0j0
  · exact n12097_0_0j1
  · exact n12097_0_0j2
  · exact n12097_0_0j3
  · exact n12097_0_0j4
  · exact n12097_0_0j5
  · exact n12097_0_0j6
  · exact n12097_0_0j7
  · exact n12097_0_0j8
  · exact n12097_0_0j9
  · exact n12097_0_0j10
private theorem n12098_0_0j0 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t0
private theorem n12098_0_0j1 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t1
private theorem n12098_0_0j2 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t2
private theorem n12098_0_0j3 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t3
private theorem n12098_0_0j5 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t5
private theorem n12098_0_0j6 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12098_0_0v (fun _ => activeSpan140) n12098_0_0t6
private theorem n12098_0_0j7 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t7
private theorem n12098_0_0j8 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t8
private theorem n12098_0_0j9 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12098_0_0v (by simp) n12098_0_0t9
private theorem n12098_0_0j4 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12098_valid endpointValue12099_valid endpointPass12098_4
private theorem n12098_0_0j10 : SpanFeatureComponent (atomOwner ⟨12098,by decide⟩) 140 (⟨19,27,by decide,by decide⟩ : ℚ) (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12098_valid endpointValue12099_valid endpointPass12098_10
theorem atomReplay12098 : Numerics.SpanFeatureBounds (atomOwner ⟨12098,by decide⟩) (atomSpan ⟨12098,by decide⟩) (atomLeft ⟨12098,by decide⟩) (atomRight ⟨12098,by decide⟩) := by
  have hs : atomSpan ⟨12098,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12098,by decide⟩ = (⟨19,27,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12098,by decide⟩ = (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12098_0_0j0
  · exact n12098_0_0j1
  · exact n12098_0_0j2
  · exact n12098_0_0j3
  · exact n12098_0_0j4
  · exact n12098_0_0j5
  · exact n12098_0_0j6
  · exact n12098_0_0j7
  · exact n12098_0_0j8
  · exact n12098_0_0j9
  · exact n12098_0_0j10
private theorem n12099_0_0j0 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t0
private theorem n12099_0_0j1 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t1
private theorem n12099_0_0j2 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t2
private theorem n12099_0_0j3 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t3
private theorem n12099_0_0j5 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t5
private theorem n12099_0_0j6 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12099_0_0v (fun _ => activeSpan140) n12099_0_0t6
private theorem n12099_0_0j7 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t7
private theorem n12099_0_0j8 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t8
private theorem n12099_0_0j9 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12099_0_0v (by simp) n12099_0_0t9
private theorem n12099_0_0j4 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12099_valid endpointValue12100_valid endpointPass12099_4
private theorem n12099_0_0j10 : SpanFeatureComponent (atomOwner ⟨12099,by decide⟩) 140 (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12099_valid endpointValue12100_valid endpointPass12099_10
theorem atomReplay12099 : Numerics.SpanFeatureBounds (atomOwner ⟨12099,by decide⟩) (atomSpan ⟨12099,by decide⟩) (atomLeft ⟨12099,by decide⟩) (atomRight ⟨12099,by decide⟩) := by
  have hs : atomSpan ⟨12099,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12099,by decide⟩ = (⟨1180633453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12099,by decide⟩ = (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12099_0_0j0
  · exact n12099_0_0j1
  · exact n12099_0_0j2
  · exact n12099_0_0j3
  · exact n12099_0_0j4
  · exact n12099_0_0j5
  · exact n12099_0_0j6
  · exact n12099_0_0j7
  · exact n12099_0_0j8
  · exact n12099_0_0j9
  · exact n12099_0_0j10
private theorem n12100_0_0j0 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t0
private theorem n12100_0_0j1 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t1
private theorem n12100_0_0j2 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t2
private theorem n12100_0_0j3 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t3
private theorem n12100_0_0j5 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t5
private theorem n12100_0_0j6 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12100_0_0v (fun _ => activeSpan140) n12100_0_0t6
private theorem n12100_0_0j7 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t7
private theorem n12100_0_0j8 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t8
private theorem n12100_0_0j9 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12100_0_0v (by simp) n12100_0_0t9
private theorem n12100_0_0j4 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12100_valid endpointValue12101_valid endpointPass12100_4
private theorem n12100_0_0j10 : SpanFeatureComponent (atomOwner ⟨12100,by decide⟩) 140 (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12100_valid endpointValue12101_valid endpointPass12100_10
theorem atomReplay12100 : Numerics.SpanFeatureBounds (atomOwner ⟨12100,by decide⟩) (atomSpan ⟨12100,by decide⟩) (atomLeft ⟨12100,by decide⟩) (atomRight ⟨12100,by decide⟩) := by
  have hs : atomSpan ⟨12100,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12100,by decide⟩ = (⟨3984686911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12100,by decide⟩ = (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12100_0_0j0
  · exact n12100_0_0j1
  · exact n12100_0_0j2
  · exact n12100_0_0j3
  · exact n12100_0_0j4
  · exact n12100_0_0j5
  · exact n12100_0_0j6
  · exact n12100_0_0j7
  · exact n12100_0_0j8
  · exact n12100_0_0j9
  · exact n12100_0_0j10
private theorem n12101_0_0j0 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t0
private theorem n12101_0_0j1 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t1
private theorem n12101_0_0j2 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t2
private theorem n12101_0_0j3 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t3
private theorem n12101_0_0j5 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t5
private theorem n12101_0_0j6 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12101_0_0v (fun _ => activeSpan140) n12101_0_0t6
private theorem n12101_0_0j7 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t7
private theorem n12101_0_0j8 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t8
private theorem n12101_0_0j9 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12101_0_0v (by simp) n12101_0_0t9
private theorem n12101_0_0j4 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12101_valid endpointValue12102_valid endpointPass12101_4
private theorem n12101_0_0j10 : SpanFeatureComponent (atomOwner ⟨12101,by decide⟩) 140 (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) (⟨18448077,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12101_valid endpointValue12102_valid endpointPass12101_10
theorem atomReplay12101 : Numerics.SpanFeatureBounds (atomOwner ⟨12101,by decide⟩) (atomSpan ⟨12101,by decide⟩) (atomLeft ⟨12101,by decide⟩) (atomRight ⟨12101,by decide⟩) := by
  have hs : atomSpan ⟨12101,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12101,by decide⟩ = (⟨6375577313,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12101,by decide⟩ = (⟨18448077,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12101_0_0j0
  · exact n12101_0_0j1
  · exact n12101_0_0j2
  · exact n12101_0_0j3
  · exact n12101_0_0j4
  · exact n12101_0_0j5
  · exact n12101_0_0j6
  · exact n12101_0_0j7
  · exact n12101_0_0j8
  · exact n12101_0_0j9
  · exact n12101_0_0j10
private theorem n12102_0_0j0 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t0
private theorem n12102_0_0j1 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t1
private theorem n12102_0_0j2 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t2
private theorem n12102_0_0j3 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t3
private theorem n12102_0_0j5 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t5
private theorem n12102_0_0j6 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12102_0_0v (fun _ => activeSpan140) n12102_0_0t6
private theorem n12102_0_0j7 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t7
private theorem n12102_0_0j8 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t8
private theorem n12102_0_0j9 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12102_0_0v (by simp) n12102_0_0t9
private theorem n12102_0_0j4 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12102_valid endpointValue12103_valid endpointPass12102_4
private theorem n12102_0_0j10 : SpanFeatureComponent (atomOwner ⟨12102,by decide⟩) 140 (⟨18448077,26214400,by decide,by decide⟩ : ℚ) (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12102_valid endpointValue12103_valid endpointPass12102_10
theorem atomReplay12102 : Numerics.SpanFeatureBounds (atomOwner ⟨12102,by decide⟩) (atomSpan ⟨12102,by decide⟩) (atomLeft ⟨12102,by decide⟩) (atomRight ⟨12102,by decide⟩) := by
  have hs : atomSpan ⟨12102,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12102,by decide⟩ = (⟨18448077,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12102,by decide⟩ = (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12102_0_0j0
  · exact n12102_0_0j1
  · exact n12102_0_0j2
  · exact n12102_0_0j3
  · exact n12102_0_0j4
  · exact n12102_0_0j5
  · exact n12102_0_0j6
  · exact n12102_0_0j7
  · exact n12102_0_0j8
  · exact n12102_0_0j9
  · exact n12102_0_0j10
private theorem n12103_0_0j0 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t0
private theorem n12103_0_0j1 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t1
private theorem n12103_0_0j2 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t2
private theorem n12103_0_0j3 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t3
private theorem n12103_0_0j5 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t5
private theorem n12103_0_0j6 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12103_0_0v (fun _ => activeSpan140) n12103_0_0t6
private theorem n12103_0_0j7 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t7
private theorem n12103_0_0j8 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t8
private theorem n12103_0_0j9 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12103_0_0v (by simp) n12103_0_0t9
private theorem n12103_0_0j4 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12103_valid endpointValue12104_valid endpointPass12103_4
private theorem n12103_0_0j10 : SpanFeatureComponent (atomOwner ⟨12103,by decide⟩) 140 (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12103_valid endpointValue12104_valid endpointPass12103_10
theorem atomReplay12103 : Numerics.SpanFeatureBounds (atomOwner ⟨12103,by decide⟩) (atomSpan ⟨12103,by decide⟩) (atomLeft ⟨12103,by decide⟩) (atomRight ⟨12103,by decide⟩) := by
  have hs : atomSpan ⟨12103,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12103,by decide⟩ = (⟨6375733351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12103,by decide⟩ = (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12103_0_0j0
  · exact n12103_0_0j1
  · exact n12103_0_0j2
  · exact n12103_0_0j3
  · exact n12103_0_0j4
  · exact n12103_0_0j5
  · exact n12103_0_0j6
  · exact n12103_0_0j7
  · exact n12103_0_0j8
  · exact n12103_0_0j9
  · exact n12103_0_0j10
private theorem n12104_0_0j0 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t0
private theorem n12104_0_0j1 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t1
private theorem n12104_0_0j2 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t2
private theorem n12104_0_0j3 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t3
private theorem n12104_0_0j5 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t5
private theorem n12104_0_0j6 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12104_0_0v (fun _ => activeSpan140) n12104_0_0t6
private theorem n12104_0_0j7 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t7
private theorem n12104_0_0j8 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t8
private theorem n12104_0_0j9 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12104_0_0v (by simp) n12104_0_0t9
private theorem n12104_0_0j4 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12104_valid endpointValue12105_valid endpointPass12104_4
private theorem n12104_0_0j10 : SpanFeatureComponent (atomOwner ⟨12104,by decide⟩) 140 (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12104_valid endpointValue12105_valid endpointPass12104_10
theorem atomReplay12104 : Numerics.SpanFeatureBounds (atomOwner ⟨12104,by decide⟩) (atomSpan ⟨12104,by decide⟩) (atomLeft ⟨12104,by decide⟩) (atomRight ⟨12104,by decide⟩) := by
  have hs : atomSpan ⟨12104,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12104,by decide⟩ = (⟨3984881957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12104,by decide⟩ = (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12104_0_0j0
  · exact n12104_0_0j1
  · exact n12104_0_0j2
  · exact n12104_0_0j3
  · exact n12104_0_0j4
  · exact n12104_0_0j5
  · exact n12104_0_0j6
  · exact n12104_0_0j7
  · exact n12104_0_0j8
  · exact n12104_0_0j9
  · exact n12104_0_0j10
private theorem n12105_0_0j0 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t0
private theorem n12105_0_0j1 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t1
private theorem n12105_0_0j2 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t2
private theorem n12105_0_0j3 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t3
private theorem n12105_0_0j5 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t5
private theorem n12105_0_0j6 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12105_0_0v (fun _ => activeSpan140) n12105_0_0t6
private theorem n12105_0_0j7 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t7
private theorem n12105_0_0j8 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t8
private theorem n12105_0_0j9 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12105_0_0v (by simp) n12105_0_0t9
private theorem n12105_0_0j4 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12105_valid endpointValue12106_valid endpointPass12105_4
private theorem n12105_0_0j10 : SpanFeatureComponent (atomOwner ⟨12105,by decide⟩) 140 (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) (⟨12453059,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12105_valid endpointValue12106_valid endpointPass12105_10
theorem atomReplay12105 : Numerics.SpanFeatureBounds (atomOwner ⟨12105,by decide⟩) (atomSpan ⟨12105,by decide⟩) (atomLeft ⟨12105,by decide⟩) (atomRight ⟨12105,by decide⟩) := by
  have hs : atomSpan ⟨12105,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12105,by decide⟩ = (⟨1180720139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12105,by decide⟩ = (⟨12453059,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12105_0_0j0
  · exact n12105_0_0j1
  · exact n12105_0_0j2
  · exact n12105_0_0j3
  · exact n12105_0_0j4
  · exact n12105_0_0j5
  · exact n12105_0_0j6
  · exact n12105_0_0j7
  · exact n12105_0_0j8
  · exact n12105_0_0j9
  · exact n12105_0_0j10
private theorem n12106_0_0j0 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t0
private theorem n12106_0_0j1 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t1
private theorem n12106_0_0j2 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t2
private theorem n12106_0_0j3 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t3
private theorem n12106_0_0j5 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t5
private theorem n12106_0_0j6 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12106_0_0v (fun _ => activeSpan140) n12106_0_0t6
private theorem n12106_0_0j7 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t7
private theorem n12106_0_0j8 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t8
private theorem n12106_0_0j9 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12106_0_0v (by simp) n12106_0_0t9
private theorem n12106_0_0j4 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12106_valid endpointValue12107_valid endpointPass12106_4
private theorem n12106_0_0j10 : SpanFeatureComponent (atomOwner ⟨12106,by decide⟩) 140 (⟨12453059,17694720,by decide,by decide⟩ : ℚ) (⟨29519077,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12106_valid endpointValue12107_valid endpointPass12106_10
theorem atomReplay12106 : Numerics.SpanFeatureBounds (atomOwner ⟨12106,by decide⟩) (atomSpan ⟨12106,by decide⟩) (atomLeft ⟨12106,by decide⟩) (atomRight ⟨12106,by decide⟩) := by
  have hs : atomSpan ⟨12106,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12106,by decide⟩ = (⟨12453059,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12106,by decide⟩ = (⟨29519077,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12106_0_0j0
  · exact n12106_0_0j1
  · exact n12106_0_0j2
  · exact n12106_0_0j3
  · exact n12106_0_0j4
  · exact n12106_0_0j5
  · exact n12106_0_0j6
  · exact n12106_0_0j7
  · exact n12106_0_0j8
  · exact n12106_0_0j9
  · exact n12106_0_0j10
private theorem n12107_0_0j0 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t0
private theorem n12107_0_0j1 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t1
private theorem n12107_0_0j2 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t2
private theorem n12107_0_0j3 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t3
private theorem n12107_0_0j5 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t5
private theorem n12107_0_0j6 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12107_0_0v (fun _ => activeSpan140) n12107_0_0t6
private theorem n12107_0_0j7 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t7
private theorem n12107_0_0j8 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t8
private theorem n12107_0_0j9 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12107_0_0v (by simp) n12107_0_0t9
private theorem n12107_0_0j4 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12107_valid endpointValue12108_valid endpointPass12107_4
private theorem n12107_0_0j10 : SpanFeatureComponent (atomOwner ⟨12107,by decide⟩) 140 (⟨29519077,41943040,by decide,by decide⟩ : ℚ) (⟨498146437,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12107_valid endpointValue12108_valid endpointPass12107_10
theorem atomReplay12107 : Numerics.SpanFeatureBounds (atomOwner ⟨12107,by decide⟩) (atomSpan ⟨12107,by decide⟩) (atomLeft ⟨12107,by decide⟩) (atomRight ⟨12107,by decide⟩) := by
  have hs : atomSpan ⟨12107,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12107,by decide⟩ = (⟨29519077,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12107,by decide⟩ = (⟨498146437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12107_0_0j0
  · exact n12107_0_0j1
  · exact n12107_0_0j2
  · exact n12107_0_0j3
  · exact n12107_0_0j4
  · exact n12107_0_0j5
  · exact n12107_0_0j6
  · exact n12107_0_0j7
  · exact n12107_0_0j8
  · exact n12107_0_0j9
  · exact n12107_0_0j10
private theorem n12108_0_0j0 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t0
private theorem n12108_0_0j1 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t1
private theorem n12108_0_0j2 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t2
private theorem n12108_0_0j3 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t3
private theorem n12108_0_0j5 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t5
private theorem n12108_0_0j6 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12108_0_0v (fun _ => activeSpan140) n12108_0_0t6
private theorem n12108_0_0j7 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t7
private theorem n12108_0_0j8 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t8
private theorem n12108_0_0j9 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12108_0_0v (by simp) n12108_0_0t9
private theorem n12108_0_0j4 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12108_valid endpointValue12109_valid endpointPass12108_4
private theorem n12108_0_0j10 : SpanFeatureComponent (atomOwner ⟨12108,by decide⟩) 140 (⟨498146437,707788800,by decide,by decide⟩ : ℚ) (⟨236161149,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12108_valid endpointValue12109_valid endpointPass12108_10
theorem atomReplay12108 : Numerics.SpanFeatureBounds (atomOwner ⟨12108,by decide⟩) (atomSpan ⟨12108,by decide⟩) (atomLeft ⟨12108,by decide⟩) (atomRight ⟨12108,by decide⟩) := by
  have hs : atomSpan ⟨12108,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12108,by decide⟩ = (⟨498146437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12108,by decide⟩ = (⟨236161149,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12108_0_0j0
  · exact n12108_0_0j1
  · exact n12108_0_0j2
  · exact n12108_0_0j3
  · exact n12108_0_0j4
  · exact n12108_0_0j5
  · exact n12108_0_0j6
  · exact n12108_0_0j7
  · exact n12108_0_0j8
  · exact n12108_0_0j9
  · exact n12108_0_0j10
private theorem n12109_0_0j0 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t0
private theorem n12109_0_0j1 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t1
private theorem n12109_0_0j2 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t2
private theorem n12109_0_0j3 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t3
private theorem n12109_0_0j5 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t5
private theorem n12109_0_0j6 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12109_0_0v (fun _ => activeSpan140) n12109_0_0t6
private theorem n12109_0_0j7 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t7
private theorem n12109_0_0j8 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t8
private theorem n12109_0_0j9 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12109_0_0v (by simp) n12109_0_0t9
private theorem n12109_0_0j4 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12109_valid endpointValue12110_valid endpointPass12109_4
private theorem n12109_0_0j10 : SpanFeatureComponent (atomOwner ⟨12109,by decide⟩) 140 (⟨236161149,335544320,by decide,by decide⟩ : ℚ) (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12109_valid endpointValue12110_valid endpointPass12109_10
theorem atomReplay12109 : Numerics.SpanFeatureBounds (atomOwner ⟨12109,by decide⟩) (atomSpan ⟨12109,by decide⟩) (atomLeft ⟨12109,by decide⟩) (atomRight ⟨12109,by decide⟩) := by
  have hs : atomSpan ⟨12109,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12109,by decide⟩ = (⟨236161149,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12109,by decide⟩ = (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12109_0_0j0
  · exact n12109_0_0j1
  · exact n12109_0_0j2
  · exact n12109_0_0j3
  · exact n12109_0_0j4
  · exact n12109_0_0j5
  · exact n12109_0_0j6
  · exact n12109_0_0j7
  · exact n12109_0_0j8
  · exact n12109_0_0j9
  · exact n12109_0_0j10
private theorem n12110_0_0j0 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t0
private theorem n12110_0_0j1 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t1
private theorem n12110_0_0j2 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t2
private theorem n12110_0_0j3 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t3
private theorem n12110_0_0j5 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t5
private theorem n12110_0_0j6 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12110_0_0v (fun _ => activeSpan140) n12110_0_0t6
private theorem n12110_0_0j7 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t7
private theorem n12110_0_0j8 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t8
private theorem n12110_0_0j9 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12110_0_0v (by simp) n12110_0_0t9
private theorem n12110_0_0j4 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12110_valid endpointValue12111_valid endpointPass12110_4
private theorem n12110_0_0j10 : SpanFeatureComponent (atomOwner ⟨12110,by decide⟩) 140 (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) (⟨288293,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12110_valid endpointValue12111_valid endpointPass12110_10
theorem atomReplay12110 : Numerics.SpanFeatureBounds (atomOwner ⟨12110,by decide⟩) (atomSpan ⟨12110,by decide⟩) (atomLeft ⟨12110,by decide⟩) (atomRight ⟨12110,by decide⟩) := by
  have hs : atomSpan ⟨12110,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12110,by decide⟩ = (⟨3985267177,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12110,by decide⟩ = (⟨288293,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12110_0_0j0
  · exact n12110_0_0j1
  · exact n12110_0_0j2
  · exact n12110_0_0j3
  · exact n12110_0_0j4
  · exact n12110_0_0j5
  · exact n12110_0_0j6
  · exact n12110_0_0j7
  · exact n12110_0_0j8
  · exact n12110_0_0j9
  · exact n12110_0_0j10
private theorem n12111_0_0j0 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t0
private theorem n12111_0_0j1 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t1
private theorem n12111_0_0j2 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t2
private theorem n12111_0_0j3 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t3
private theorem n12111_0_0j5 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t5
private theorem n12111_0_0j6 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12111_0_0v (fun _ => activeSpan140) n12111_0_0t6
private theorem n12111_0_0j7 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t7
private theorem n12111_0_0j8 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t8
private theorem n12111_0_0j9 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12111_0_0v (by simp) n12111_0_0t9
private theorem n12111_0_0j4 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12111_valid endpointValue12112_valid endpointPass12111_4
private theorem n12111_0_0j10 : SpanFeatureComponent (atomOwner ⟨12111,by decide⟩) 140 (⟨288293,409600,by decide,by decide⟩ : ℚ) (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12111_valid endpointValue12112_valid endpointPass12111_10
theorem atomReplay12111 : Numerics.SpanFeatureBounds (atomOwner ⟨12111,by decide⟩) (atomSpan ⟨12111,by decide⟩) (atomLeft ⟨12111,by decide⟩) (atomRight ⟨12111,by decide⟩) := by
  have hs : atomSpan ⟨12111,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12111,by decide⟩ = (⟨288293,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12111,by decide⟩ = (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12111_0_0j0
  · exact n12111_0_0j1
  · exact n12111_0_0j2
  · exact n12111_0_0j3
  · exact n12111_0_0j4
  · exact n12111_0_0j5
  · exact n12111_0_0j6
  · exact n12111_0_0j7
  · exact n12111_0_0j8
  · exact n12111_0_0j9
  · exact n12111_0_0j10
private theorem n12112_0_0j0 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t0
private theorem n12112_0_0j1 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t1
private theorem n12112_0_0j2 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t2
private theorem n12112_0_0j3 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t3
private theorem n12112_0_0j5 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t5
private theorem n12112_0_0j6 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12112_0_0v (fun _ => activeSpan140) n12112_0_0t6
private theorem n12112_0_0j7 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t7
private theorem n12112_0_0j8 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t8
private theorem n12112_0_0j9 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12112_0_0v (by simp) n12112_0_0t9
private theorem n12112_0_0j4 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12112_valid endpointValue12113_valid endpointPass12112_4
private theorem n12112_0_0j10 : SpanFeatureComponent (atomOwner ⟨12112,by decide⟩) 140 (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12112_valid endpointValue12113_valid endpointPass12112_10
theorem atomReplay12112 : Numerics.SpanFeatureBounds (atomOwner ⟨12112,by decide⟩) (atomSpan ⟨12112,by decide⟩) (atomLeft ⟨12112,by decide⟩) (atomRight ⟨12112,by decide⟩) := by
  have hs : atomSpan ⟨12112,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12112,by decide⟩ = (⟨31883279183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12112,by decide⟩ = (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12112_0_0j0
  · exact n12112_0_0j1
  · exact n12112_0_0j2
  · exact n12112_0_0j3
  · exact n12112_0_0j4
  · exact n12112_0_0j5
  · exact n12112_0_0j6
  · exact n12112_0_0j7
  · exact n12112_0_0j8
  · exact n12112_0_0j9
  · exact n12112_0_0j10
private theorem n12113_0_0j0 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t0
private theorem n12113_0_0j1 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t1
private theorem n12113_0_0j2 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t2
private theorem n12113_0_0j3 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t3
private theorem n12113_0_0j5 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t5
private theorem n12113_0_0j6 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12113_0_0v (fun _ => activeSpan140) n12113_0_0t6
private theorem n12113_0_0j7 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t7
private theorem n12113_0_0j8 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t8
private theorem n12113_0_0j9 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12113_0_0v (by simp) n12113_0_0t9
private theorem n12113_0_0j4 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12113_valid endpointValue12114_valid endpointPass12113_4
private theorem n12113_0_0j10 : SpanFeatureComponent (atomOwner ⟨12113,by decide⟩) 140 (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) (⟨99638791,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12113_valid endpointValue12114_valid endpointPass12113_10
theorem atomReplay12113 : Numerics.SpanFeatureBounds (atomOwner ⟨12113,by decide⟩) (atomSpan ⟨12113,by decide⟩) (atomLeft ⟨12113,by decide⟩) (atomRight ⟨12113,by decide⟩) := by
  have hs : atomSpan ⟨12113,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12113,by decide⟩ = (⟨797091451,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12113,by decide⟩ = (⟨99638791,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12113_0_0j0
  · exact n12113_0_0j1
  · exact n12113_0_0j2
  · exact n12113_0_0j3
  · exact n12113_0_0j4
  · exact n12113_0_0j5
  · exact n12113_0_0j6
  · exact n12113_0_0j7
  · exact n12113_0_0j8
  · exact n12113_0_0j9
  · exact n12113_0_0j10
private theorem n12114_0_0j0 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t0
private theorem n12114_0_0j1 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t1
private theorem n12114_0_0j2 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t2
private theorem n12114_0_0j3 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t3
private theorem n12114_0_0j5 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t5
private theorem n12114_0_0j6 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12114_0_0v (fun _ => activeSpan140) n12114_0_0t6
private theorem n12114_0_0j7 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t7
private theorem n12114_0_0j8 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t8
private theorem n12114_0_0j9 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12114_0_0v (by simp) n12114_0_0t9
private theorem n12114_0_0j4 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12114_valid endpointValue12115_valid endpointPass12114_4
private theorem n12114_0_0j10 : SpanFeatureComponent (atomOwner ⟨12114,by decide⟩) 140 (⟨99638791,141557760,by decide,by decide⟩ : ℚ) (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12114_valid endpointValue12115_valid endpointPass12114_10
theorem atomReplay12114 : Numerics.SpanFeatureBounds (atomOwner ⟨12114,by decide⟩) (atomSpan ⟨12114,by decide⟩) (atomLeft ⟨12114,by decide⟩) (atomRight ⟨12114,by decide⟩) := by
  have hs : atomSpan ⟨12114,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12114,by decide⟩ = (⟨99638791,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12114,by decide⟩ = (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12114_0_0j0
  · exact n12114_0_0j1
  · exact n12114_0_0j2
  · exact n12114_0_0j3
  · exact n12114_0_0j4
  · exact n12114_0_0j5
  · exact n12114_0_0j6
  · exact n12114_0_0j7
  · exact n12114_0_0j8
  · exact n12114_0_0j9
  · exact n12114_0_0j10
private theorem n12115_0_0j0 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t0
private theorem n12115_0_0j1 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t1
private theorem n12115_0_0j2 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t2
private theorem n12115_0_0j3 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t3
private theorem n12115_0_0j5 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t5
private theorem n12115_0_0j6 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12115_0_0v (fun _ => activeSpan140) n12115_0_0t6
private theorem n12115_0_0j7 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t7
private theorem n12115_0_0j8 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t8
private theorem n12115_0_0j9 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12115_0_0v (by simp) n12115_0_0t9
private theorem n12115_0_0j4 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12115_valid endpointValue12116_valid endpointPass12115_4
private theorem n12115_0_0j10 : SpanFeatureComponent (atomOwner ⟨12115,by decide⟩) 140 (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) (⟨147616503,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12115_valid endpointValue12116_valid endpointPass12115_10
theorem atomReplay12115 : Numerics.SpanFeatureBounds (atomOwner ⟨12115,by decide⟩) (atomSpan ⟨12115,by decide⟩) (atomLeft ⟨12115,by decide⟩) (atomRight ⟨12115,by decide⟩) := by
  have hs : atomSpan ⟨12115,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12115,by decide⟩ = (⟨31884789331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12115,by decide⟩ = (⟨147616503,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12115_0_0j0
  · exact n12115_0_0j1
  · exact n12115_0_0j2
  · exact n12115_0_0j3
  · exact n12115_0_0j4
  · exact n12115_0_0j5
  · exact n12115_0_0j6
  · exact n12115_0_0j7
  · exact n12115_0_0j8
  · exact n12115_0_0j9
  · exact n12115_0_0j10
private theorem n12116_0_0j0 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t0
private theorem n12116_0_0j1 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t1
private theorem n12116_0_0j2 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t2
private theorem n12116_0_0j3 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t3
private theorem n12116_0_0j5 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t5
private theorem n12116_0_0j6 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12116_0_0v (fun _ => activeSpan140) n12116_0_0t6
private theorem n12116_0_0j7 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t7
private theorem n12116_0_0j8 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t8
private theorem n12116_0_0j9 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12116_0_0v (by simp) n12116_0_0t9
private theorem n12116_0_0j4 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12116_valid endpointValue12117_valid endpointPass12116_4
private theorem n12116_0_0j10 : SpanFeatureComponent (atomOwner ⟨12116,by decide⟩) 140 (⟨147616503,209715200,by decide,by decide⟩ : ℚ) (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12116_valid endpointValue12117_valid endpointPass12116_10
theorem atomReplay12116 : Numerics.SpanFeatureBounds (atomOwner ⟨12116,by decide⟩) (atomSpan ⟨12116,by decide⟩) (atomLeft ⟨12116,by decide⟩) (atomRight ⟨12116,by decide⟩) := by
  have hs : atomSpan ⟨12116,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12116,by decide⟩ = (⟨147616503,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12116,by decide⟩ = (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12116_0_0j0
  · exact n12116_0_0j1
  · exact n12116_0_0j2
  · exact n12116_0_0j3
  · exact n12116_0_0j4
  · exact n12116_0_0j5
  · exact n12116_0_0j6
  · exact n12116_0_0j7
  · exact n12116_0_0j8
  · exact n12116_0_0j9
  · exact n12116_0_0j10
private theorem n12117_0_0j0 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t0
private theorem n12117_0_0j1 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t1
private theorem n12117_0_0j2 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t2
private theorem n12117_0_0j3 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t3
private theorem n12117_0_0j5 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t5
private theorem n12117_0_0j6 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12117_0_0v (fun _ => activeSpan140) n12117_0_0t6
private theorem n12117_0_0j7 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t7
private theorem n12117_0_0j8 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t8
private theorem n12117_0_0j9 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12117_0_0v (by simp) n12117_0_0t9
private theorem n12117_0_0j4 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12117_valid endpointValue12118_valid endpointPass12117_4
private theorem n12117_0_0j10 : SpanFeatureComponent (atomOwner ⟨12117,by decide⟩) 140 (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) (⟨62277173,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12117_valid endpointValue12118_valid endpointPass12117_10
theorem atomReplay12117 : Numerics.SpanFeatureBounds (atomOwner ⟨12117,by decide⟩) (atomSpan ⟨12117,by decide⟩) (atomLeft ⟨12117,by decide⟩) (atomRight ⟨12117,by decide⟩) := by
  have hs : atomSpan ⟨12117,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12117,by decide⟩ = (⟨6377107813,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12117,by decide⟩ = (⟨62277173,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12117_0_0j0
  · exact n12117_0_0j1
  · exact n12117_0_0j2
  · exact n12117_0_0j3
  · exact n12117_0_0j4
  · exact n12117_0_0j5
  · exact n12117_0_0j6
  · exact n12117_0_0j7
  · exact n12117_0_0j8
  · exact n12117_0_0j9
  · exact n12117_0_0j10
private theorem n12118_0_0j0 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t0
private theorem n12118_0_0j1 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t1
private theorem n12118_0_0j2 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t2
private theorem n12118_0_0j3 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t3
private theorem n12118_0_0j5 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t5
private theorem n12118_0_0j6 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12118_0_0v (fun _ => activeSpan140) n12118_0_0t6
private theorem n12118_0_0j7 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t7
private theorem n12118_0_0j8 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t8
private theorem n12118_0_0j9 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12118_0_0v (by simp) n12118_0_0t9
private theorem n12118_0_0j4 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12118_valid endpointValue12119_valid endpointPass12118_4
private theorem n12118_0_0j10 : SpanFeatureComponent (atomOwner ⟨12118,by decide⟩) 140 (⟨62277173,88473600,by decide,by decide⟩ : ℚ) (⟨47238941,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12118_valid endpointValue12119_valid endpointPass12118_10
theorem atomReplay12118 : Numerics.SpanFeatureBounds (atomOwner ⟨12118,by decide⟩) (atomSpan ⟨12118,by decide⟩) (atomLeft ⟨12118,by decide⟩) (atomRight ⟨12118,by decide⟩) := by
  have hs : atomSpan ⟨12118,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12118,by decide⟩ = (⟨62277173,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12118,by decide⟩ = (⟨47238941,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12118_0_0j0
  · exact n12118_0_0j1
  · exact n12118_0_0j2
  · exact n12118_0_0j3
  · exact n12118_0_0j4
  · exact n12118_0_0j5
  · exact n12118_0_0j6
  · exact n12118_0_0j7
  · exact n12118_0_0j8
  · exact n12118_0_0j9
  · exact n12118_0_0j10
private theorem n12119_0_0j0 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t0
private theorem n12119_0_0j1 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t1
private theorem n12119_0_0j2 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t2
private theorem n12119_0_0j3 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t3
private theorem n12119_0_0j5 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t5
private theorem n12119_0_0j6 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12119_0_0v (fun _ => activeSpan140) n12119_0_0t6
private theorem n12119_0_0j7 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t7
private theorem n12119_0_0j8 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t8
private theorem n12119_0_0j9 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12119_0_0v (by simp) n12119_0_0t9
private theorem n12119_0_0j4 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12119_valid endpointValue12120_valid endpointPass12119_4
private theorem n12119_0_0j10 : SpanFeatureComponent (atomOwner ⟨12119,by decide⟩) 140 (⟨47238941,67108864,by decide,by decide⟩ : ℚ) (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12119_valid endpointValue12120_valid endpointPass12119_10
theorem atomReplay12119 : Numerics.SpanFeatureBounds (atomOwner ⟨12119,by decide⟩) (atomSpan ⟨12119,by decide⟩) (atomLeft ⟨12119,by decide⟩) (atomRight ⟨12119,by decide⟩) := by
  have hs : atomSpan ⟨12119,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12119,by decide⟩ = (⟨47238941,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12119,by decide⟩ = (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12119_0_0j0
  · exact n12119_0_0j1
  · exact n12119_0_0j2
  · exact n12119_0_0j3
  · exact n12119_0_0j4
  · exact n12119_0_0j5
  · exact n12119_0_0j6
  · exact n12119_0_0j7
  · exact n12119_0_0j8
  · exact n12119_0_0j9
  · exact n12119_0_0j10
private theorem n12120_0_0j0 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t0
private theorem n12120_0_0j1 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t1
private theorem n12120_0_0j2 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t2
private theorem n12120_0_0j3 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t3
private theorem n12120_0_0j5 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t5
private theorem n12120_0_0j6 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12120_0_0v (fun _ => activeSpan140) n12120_0_0t6
private theorem n12120_0_0j7 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t7
private theorem n12120_0_0j8 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t8
private theorem n12120_0_0j9 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12120_0_0v (by simp) n12120_0_0t9
private theorem n12120_0_0j4 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12120_valid endpointValue12121_valid endpointPass12120_4
private theorem n12120_0_0j10 : SpanFeatureComponent (atomOwner ⟨12120,by decide⟩) 140 (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12120_valid endpointValue12121_valid endpointPass12120_10
theorem atomReplay12120 : Numerics.SpanFeatureBounds (atomOwner ⟨12120,by decide⟩) (atomSpan ⟨12120,by decide⟩) (atomLeft ⟨12120,by decide⟩) (atomRight ⟨12120,by decide⟩) := by
  have hs : atomSpan ⟨12120,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12120,by decide⟩ = (⟨3985832107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12120,by decide⟩ = (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12120_0_0j0
  · exact n12120_0_0j1
  · exact n12120_0_0j2
  · exact n12120_0_0j3
  · exact n12120_0_0j4
  · exact n12120_0_0j5
  · exact n12120_0_0j6
  · exact n12120_0_0j7
  · exact n12120_0_0j8
  · exact n12120_0_0j9
  · exact n12120_0_0j10
private theorem n12121_0_0j0 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t0
private theorem n12121_0_0j1 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t1
private theorem n12121_0_0j2 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t2
private theorem n12121_0_0j3 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t3
private theorem n12121_0_0j5 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t5
private theorem n12121_0_0j6 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12121_0_0v (fun _ => activeSpan140) n12121_0_0t6
private theorem n12121_0_0j7 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t7
private theorem n12121_0_0j8 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t8
private theorem n12121_0_0j9 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12121_0_0v (by simp) n12121_0_0t9
private theorem n12121_0_0j4 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12121_valid endpointValue12122_valid endpointPass12121_4
private theorem n12121_0_0j10 : SpanFeatureComponent (atomOwner ⟨12121,by decide⟩) 140 (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) (⟨3690671,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12121_valid endpointValue12122_valid endpointPass12121_10
theorem atomReplay12121 : Numerics.SpanFeatureBounds (atomOwner ⟨12121,by decide⟩) (atomSpan ⟨12121,by decide⟩) (atomLeft ⟨12121,by decide⟩) (atomRight ⟨12121,by decide⟩) := by
  have hs : atomSpan ⟨12121,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12121,by decide⟩ = (⟨31887027613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12121,by decide⟩ = (⟨3690671,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12121_0_0j0
  · exact n12121_0_0j1
  · exact n12121_0_0j2
  · exact n12121_0_0j3
  · exact n12121_0_0j4
  · exact n12121_0_0j5
  · exact n12121_0_0j6
  · exact n12121_0_0j7
  · exact n12121_0_0j8
  · exact n12121_0_0j9
  · exact n12121_0_0j10
private theorem n12122_0_0j0 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t0
private theorem n12122_0_0j1 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t1
private theorem n12122_0_0j2 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t2
private theorem n12122_0_0j3 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t3
private theorem n12122_0_0j5 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t5
private theorem n12122_0_0j6 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12122_0_0v (fun _ => activeSpan140) n12122_0_0t6
private theorem n12122_0_0j7 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t7
private theorem n12122_0_0j8 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t8
private theorem n12122_0_0j9 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12122_0_0v (by simp) n12122_0_0t9
private theorem n12122_0_0j4 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12122_valid endpointValue12123_valid endpointPass12122_4
private theorem n12122_0_0j10 : SpanFeatureComponent (atomOwner ⟨12122,by decide⟩) 140 (⟨3690671,5242880,by decide,by decide⟩ : ℚ) (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12122_valid endpointValue12123_valid endpointPass12122_10
theorem atomReplay12122 : Numerics.SpanFeatureBounds (atomOwner ⟨12122,by decide⟩) (atomSpan ⟨12122,by decide⟩) (atomLeft ⟨12122,by decide⟩) (atomRight ⟨12122,by decide⟩) := by
  have hs : atomSpan ⟨12122,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12122,by decide⟩ = (⟨3690671,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12122,by decide⟩ = (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12122_0_0j0
  · exact n12122_0_0j1
  · exact n12122_0_0j2
  · exact n12122_0_0j3
  · exact n12122_0_0j4
  · exact n12122_0_0j5
  · exact n12122_0_0j6
  · exact n12122_0_0j7
  · exact n12122_0_0j8
  · exact n12122_0_0j9
  · exact n12122_0_0j10
private theorem n12123_0_0j0 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t0
private theorem n12123_0_0j1 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t1
private theorem n12123_0_0j2 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t2
private theorem n12123_0_0j3 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t3
private theorem n12123_0_0j5 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t5
private theorem n12123_0_0j6 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12123_0_0v (fun _ => activeSpan140) n12123_0_0t6
private theorem n12123_0_0j7 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t7
private theorem n12123_0_0j8 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t8
private theorem n12123_0_0j9 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12123_0_0v (by simp) n12123_0_0t9
private theorem n12123_0_0j4 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12123_valid endpointValue12124_valid endpointPass12123_4
private theorem n12123_0_0j10 : SpanFeatureComponent (atomOwner ⟨12123,by decide⟩) 140 (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12123_valid endpointValue12124_valid endpointPass12123_10
theorem atomReplay12123 : Numerics.SpanFeatureBounds (atomOwner ⟨12123,by decide⟩) (atomSpan ⟨12123,by decide⟩) (atomLeft ⟨12123,by decide⟩) (atomRight ⟨12123,by decide⟩) := by
  have hs : atomSpan ⟨12123,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12123,by decide⟩ = (⟨31887766331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12123,by decide⟩ = (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12123_0_0j0
  · exact n12123_0_0j1
  · exact n12123_0_0j2
  · exact n12123_0_0j3
  · exact n12123_0_0j4
  · exact n12123_0_0j5
  · exact n12123_0_0j6
  · exact n12123_0_0j7
  · exact n12123_0_0j8
  · exact n12123_0_0j9
  · exact n12123_0_0j10
private theorem n12124_0_0j0 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t0
private theorem n12124_0_0j1 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t1
private theorem n12124_0_0j2 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t2
private theorem n12124_0_0j3 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t3
private theorem n12124_0_0j5 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t5
private theorem n12124_0_0j6 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12124_0_0v (fun _ => activeSpan140) n12124_0_0t6
private theorem n12124_0_0j7 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t7
private theorem n12124_0_0j8 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t8
private theorem n12124_0_0j9 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12124_0_0v (by simp) n12124_0_0t9
private theorem n12124_0_0j4 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12124_valid endpointValue12125_valid endpointPass12124_4
private theorem n12124_0_0j10 : SpanFeatureComponent (atomOwner ⟨12124,by decide⟩) 140 (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12124_valid endpointValue12125_valid endpointPass12124_10
theorem atomReplay12124 : Numerics.SpanFeatureBounds (atomOwner ⟨12124,by decide⟩) (atomSpan ⟨12124,by decide⟩) (atomLeft ⟨12124,by decide⟩) (atomRight ⟨12124,by decide⟩) := by
  have hs : atomSpan ⟨12124,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12124,by decide⟩ = (⟨797203357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12124,by decide⟩ = (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12124_0_0j0
  · exact n12124_0_0j1
  · exact n12124_0_0j2
  · exact n12124_0_0j3
  · exact n12124_0_0j4
  · exact n12124_0_0j5
  · exact n12124_0_0j6
  · exact n12124_0_0j7
  · exact n12124_0_0j8
  · exact n12124_0_0j9
  · exact n12124_0_0j10
private theorem n12125_0_0j0 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t0
private theorem n12125_0_0j1 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t1
private theorem n12125_0_0j2 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t2
private theorem n12125_0_0j3 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t3
private theorem n12125_0_0j5 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t5
private theorem n12125_0_0j6 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12125_0_0v (fun _ => activeSpan140) n12125_0_0t6
private theorem n12125_0_0j7 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t7
private theorem n12125_0_0j8 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t8
private theorem n12125_0_0j9 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12125_0_0v (by simp) n12125_0_0t9
private theorem n12125_0_0j4 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12125_valid endpointValue12126_valid endpointPass12125_4
private theorem n12125_0_0j10 : SpanFeatureComponent (atomOwner ⟨12125,by decide⟩) 140 (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) (⟨973171,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12125_valid endpointValue12126_valid endpointPass12125_10
theorem atomReplay12125 : Numerics.SpanFeatureBounds (atomOwner ⟨12125,by decide⟩) (atomSpan ⟨12125,by decide⟩) (atomLeft ⟨12125,by decide⟩) (atomRight ⟨12125,by decide⟩) := by
  have hs : atomSpan ⟨12125,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12125,by decide⟩ = (⟨1181055603,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12125,by decide⟩ = (⟨973171,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12125_0_0j0
  · exact n12125_0_0j1
  · exact n12125_0_0j2
  · exact n12125_0_0j3
  · exact n12125_0_0j4
  · exact n12125_0_0j5
  · exact n12125_0_0j6
  · exact n12125_0_0j7
  · exact n12125_0_0j8
  · exact n12125_0_0j9
  · exact n12125_0_0j10
private theorem n12126_0_0j0 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t0
private theorem n12126_0_0j1 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t1
private theorem n12126_0_0j2 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t2
private theorem n12126_0_0j3 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t3
private theorem n12126_0_0j5 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t5
private theorem n12126_0_0j6 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12126_0_0v (fun _ => activeSpan140) n12126_0_0t6
private theorem n12126_0_0j7 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t7
private theorem n12126_0_0j8 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t8
private theorem n12126_0_0j9 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12126_0_0v (by simp) n12126_0_0t9
private theorem n12126_0_0j4 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12126_valid endpointValue12127_valid endpointPass12126_4
private theorem n12126_0_0j10 : SpanFeatureComponent (atomOwner ⟨12126,by decide⟩) 140 (⟨973171,1382400,by decide,by decide⟩ : ℚ) (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12126_valid endpointValue12127_valid endpointPass12126_10
theorem atomReplay12126 : Numerics.SpanFeatureBounds (atomOwner ⟨12126,by decide⟩) (atomSpan ⟨12126,by decide⟩) (atomLeft ⟨12126,by decide⟩) (atomRight ⟨12126,by decide⟩) := by
  have hs : atomSpan ⟨12126,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12126,by decide⟩ = (⟨973171,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12126,by decide⟩ = (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12126_0_0j0
  · exact n12126_0_0j1
  · exact n12126_0_0j2
  · exact n12126_0_0j3
  · exact n12126_0_0j4
  · exact n12126_0_0j5
  · exact n12126_0_0j6
  · exact n12126_0_0j7
  · exact n12126_0_0j8
  · exact n12126_0_0j9
  · exact n12126_0_0j10
private theorem n12127_0_0j0 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t0
private theorem n12127_0_0j1 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t1
private theorem n12127_0_0j2 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t2
private theorem n12127_0_0j3 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t3
private theorem n12127_0_0j5 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t5
private theorem n12127_0_0j6 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12127_0_0v (fun _ => activeSpan140) n12127_0_0t6
private theorem n12127_0_0j7 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t7
private theorem n12127_0_0j8 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t8
private theorem n12127_0_0j9 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12127_0_0v (by simp) n12127_0_0t9
private theorem n12127_0_0j4 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12127_valid endpointValue12128_valid endpointPass12127_4
private theorem n12127_0_0j10 : SpanFeatureComponent (atomOwner ⟨12127,by decide⟩) 140 (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) (⟨147637021,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12127_valid endpointValue12128_valid endpointPass12127_10
theorem atomReplay12127 : Numerics.SpanFeatureBounds (atomOwner ⟨12127,by decide⟩) (atomSpan ⟨12127,by decide⟩) (atomLeft ⟨12127,by decide⟩) (atomRight ⟨12127,by decide⟩) := by
  have hs : atomSpan ⟨12127,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12127,by decide⟩ = (⟨6377846483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12127,by decide⟩ = (⟨147637021,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12127_0_0j0
  · exact n12127_0_0j1
  · exact n12127_0_0j2
  · exact n12127_0_0j3
  · exact n12127_0_0j4
  · exact n12127_0_0j5
  · exact n12127_0_0j6
  · exact n12127_0_0j7
  · exact n12127_0_0j8
  · exact n12127_0_0j9
  · exact n12127_0_0j10

theorem replayPart378 : CoversIndices AtomReplayed 12096 12128 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12096 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12096
  · intro h
    exact atomReplay12097
  · intro h
    exact atomReplay12098
  · intro h
    exact atomReplay12099
  · intro h
    exact atomReplay12100
  · intro h
    exact atomReplay12101
  · intro h
    exact atomReplay12102
  · intro h
    exact atomReplay12103
  · intro h
    exact atomReplay12104
  · intro h
    exact atomReplay12105
  · intro h
    exact atomReplay12106
  · intro h
    exact atomReplay12107
  · intro h
    exact atomReplay12108
  · intro h
    exact atomReplay12109
  · intro h
    exact atomReplay12110
  · intro h
    exact atomReplay12111
  · intro h
    exact atomReplay12112
  · intro h
    exact atomReplay12113
  · intro h
    exact atomReplay12114
  · intro h
    exact atomReplay12115
  · intro h
    exact atomReplay12116
  · intro h
    exact atomReplay12117
  · intro h
    exact atomReplay12118
  · intro h
    exact atomReplay12119
  · intro h
    exact atomReplay12120
  · intro h
    exact atomReplay12121
  · intro h
    exact atomReplay12122
  · intro h
    exact atomReplay12123
  · intro h
    exact atomReplay12124
  · intro h
    exact atomReplay12125
  · intro h
    exact atomReplay12126
  · intro h
    exact atomReplay12127
end Frankl.CertificateFeature
