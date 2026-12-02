import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part108
import Frankl.CertificateFeatureReplay.Part106
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3456_0_0j0 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t0
private theorem n3456_0_0j1 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t1
private theorem n3456_0_0j2 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t2
private theorem n3456_0_0j3 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t3
private theorem n3456_0_0j5 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t5
private theorem n3456_0_0j6 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3456_0_0v (fun _ => activeSpan125) n3456_0_0t6
private theorem n3456_0_0j7 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t7
private theorem n3456_0_0j8 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t8
private theorem n3456_0_0j9 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3456_0_0v (by simp) n3456_0_0t9
private theorem n3456_0_0j4 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3456_valid endpointValue3457_valid endpointPass3456_4
private theorem n3456_0_0j10 : SpanFeatureComponent (atomOwner ⟨3456,by decide⟩) 125 (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) (⟨5273803,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3456_valid endpointValue3457_valid endpointPass3456_10
theorem atomReplay3456 : Numerics.SpanFeatureBounds (atomOwner ⟨3456,by decide⟩) (atomSpan ⟨3456,by decide⟩) (atomLeft ⟨3456,by decide⟩) (atomRight ⟨3456,by decide⟩) := by
  have hs : atomSpan ⟨3456,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3456,by decide⟩ = (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3456,by decide⟩ = (⟨5273803,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3456_0_0j0
  · exact n3456_0_0j1
  · exact n3456_0_0j2
  · exact n3456_0_0j3
  · exact n3456_0_0j4
  · exact n3456_0_0j5
  · exact n3456_0_0j6
  · exact n3456_0_0j7
  · exact n3456_0_0j8
  · exact n3456_0_0j9
  · exact n3456_0_0j10
private theorem n3457_0_0j0 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t0
private theorem n3457_0_0j1 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t1
private theorem n3457_0_0j2 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t2
private theorem n3457_0_0j3 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t3
private theorem n3457_0_0j5 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t5
private theorem n3457_0_0j6 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3457_0_0v (fun _ => activeSpan125) n3457_0_0t6
private theorem n3457_0_0j7 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t7
private theorem n3457_0_0j8 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t8
private theorem n3457_0_0j9 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3457_0_0v (by simp) n3457_0_0t9
private theorem n3457_0_0j4 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3457_valid endpointValue3458_valid endpointPass3457_4
private theorem n3457_0_0j10 : SpanFeatureComponent (atomOwner ⟨3457,by decide⟩) 125 (⟨5273803,8388608,by decide,by decide⟩ : ℚ) (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3457_valid endpointValue3458_valid endpointPass3457_10
theorem atomReplay3457 : Numerics.SpanFeatureBounds (atomOwner ⟨3457,by decide⟩) (atomSpan ⟨3457,by decide⟩) (atomLeft ⟨3457,by decide⟩) (atomRight ⟨3457,by decide⟩) := by
  have hs : atomSpan ⟨3457,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3457,by decide⟩ = (⟨5273803,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3457,by decide⟩ = (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3457_0_0j0
  · exact n3457_0_0j1
  · exact n3457_0_0j2
  · exact n3457_0_0j3
  · exact n3457_0_0j4
  · exact n3457_0_0j5
  · exact n3457_0_0j6
  · exact n3457_0_0j7
  · exact n3457_0_0j8
  · exact n3457_0_0j9
  · exact n3457_0_0j10
private theorem n3458_0_0j0 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t0
private theorem n3458_0_0j1 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t1
private theorem n3458_0_0j2 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t2
private theorem n3458_0_0j3 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t3
private theorem n3458_0_0j5 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t5
private theorem n3458_0_0j6 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3458_0_0v (fun _ => activeSpan125) n3458_0_0t6
private theorem n3458_0_0j7 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t7
private theorem n3458_0_0j8 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t8
private theorem n3458_0_0j9 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3458_0_0v (by simp) n3458_0_0t9
private theorem n3458_0_0j4 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3458_valid endpointValue3459_valid endpointPass3458_4
private theorem n3458_0_0j10 : SpanFeatureComponent (atomOwner ⟨3458,by decide⟩) 125 (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) (⟨679,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3458_valid endpointValue3459_valid endpointPass3458_10
theorem atomReplay3458 : Numerics.SpanFeatureBounds (atomOwner ⟨3458,by decide⟩) (atomSpan ⟨3458,by decide⟩) (atomLeft ⟨3458,by decide⟩) (atomRight ⟨3458,by decide⟩) := by
  have hs : atomSpan ⟨3458,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3458,by decide⟩ = (⟨28478930561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3458,by decide⟩ = (⟨679,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3458_0_0j0
  · exact n3458_0_0j1
  · exact n3458_0_0j2
  · exact n3458_0_0j3
  · exact n3458_0_0j4
  · exact n3458_0_0j5
  · exact n3458_0_0j6
  · exact n3458_0_0j7
  · exact n3458_0_0j8
  · exact n3458_0_0j9
  · exact n3458_0_0j10
private theorem n3459_0_0j0 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t0
private theorem n3459_0_0j1 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t1
private theorem n3459_0_0j2 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t2
private theorem n3459_0_0j3 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t3
private theorem n3459_0_0j5 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t5
private theorem n3459_0_0j6 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3459_0_0v (fun _ => activeSpan125) n3459_0_0t6
private theorem n3459_0_0j7 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t7
private theorem n3459_0_0j8 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t8
private theorem n3459_0_0j9 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3459_0_0v (by simp) n3459_0_0t9
private theorem n3459_0_0j4 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3459_valid endpointValue3460_valid endpointPass3459_4
private theorem n3459_0_0j10 : SpanFeatureComponent (atomOwner ⟨3459,by decide⟩) 125 (⟨679,1080,by decide,by decide⟩ : ℚ) (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3459_valid endpointValue3460_valid endpointPass3459_10
theorem atomReplay3459 : Numerics.SpanFeatureBounds (atomOwner ⟨3459,by decide⟩) (atomSpan ⟨3459,by decide⟩) (atomLeft ⟨3459,by decide⟩) (atomRight ⟨3459,by decide⟩) := by
  have hs : atomSpan ⟨3459,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3459,by decide⟩ = (⟨679,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3459,by decide⟩ = (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3459_0_0j0
  · exact n3459_0_0j1
  · exact n3459_0_0j2
  · exact n3459_0_0j3
  · exact n3459_0_0j4
  · exact n3459_0_0j5
  · exact n3459_0_0j6
  · exact n3459_0_0j7
  · exact n3459_0_0j8
  · exact n3459_0_0j9
  · exact n3459_0_0j10
private theorem n3460_0_0j0 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t0
private theorem n3460_0_0j1 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t1
private theorem n3460_0_0j2 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t2
private theorem n3460_0_0j3 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t3
private theorem n3460_0_0j5 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t5
private theorem n3460_0_0j6 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3460_0_0v (fun _ => activeSpan125) n3460_0_0t6
private theorem n3460_0_0j7 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t7
private theorem n3460_0_0j8 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t8
private theorem n3460_0_0j9 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3460_0_0v (by simp) n3460_0_0t9
private theorem n3460_0_0j4 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3460_valid endpointValue3461_valid endpointPass3460_4
private theorem n3460_0_0j10 : SpanFeatureComponent (atomOwner ⟨3460,by decide⟩) 125 (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3460_valid endpointValue3461_valid endpointPass3460_10
theorem atomReplay3460 : Numerics.SpanFeatureBounds (atomOwner ⟨3460,by decide⟩) (atomSpan ⟨3460,by decide⟩) (atomLeft ⟨3460,by decide⟩) (atomRight ⟨3460,by decide⟩) := by
  have hs : atomSpan ⟨3460,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3460,by decide⟩ = (⟨1054804333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3460,by decide⟩ = (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3460_0_0j0
  · exact n3460_0_0j1
  · exact n3460_0_0j2
  · exact n3460_0_0j3
  · exact n3460_0_0j4
  · exact n3460_0_0j5
  · exact n3460_0_0j6
  · exact n3460_0_0j7
  · exact n3460_0_0j8
  · exact n3460_0_0j9
  · exact n3460_0_0j10
private theorem n3461_0_0j0 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t0
private theorem n3461_0_0j1 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t1
private theorem n3461_0_0j2 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t2
private theorem n3461_0_0j3 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t3
private theorem n3461_0_0j5 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t5
private theorem n3461_0_0j6 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3461_0_0v (fun _ => activeSpan125) n3461_0_0t6
private theorem n3461_0_0j7 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t7
private theorem n3461_0_0j8 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t8
private theorem n3461_0_0j9 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3461_0_0v (by simp) n3461_0_0t9
private theorem n3461_0_0j4 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3461_valid endpointValue3462_valid endpointPass3461_4
private theorem n3461_0_0j10 : SpanFeatureComponent (atomOwner ⟨3461,by decide⟩) 125 (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3461_valid endpointValue3462_valid endpointPass3461_10
theorem atomReplay3461 : Numerics.SpanFeatureBounds (atomOwner ⟨3461,by decide⟩) (atomSpan ⟨3461,by decide⟩) (atomLeft ⟨3461,by decide⟩) (atomRight ⟨3461,by decide⟩) := by
  have hs : atomSpan ⟨3461,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3461,by decide⟩ = (⟨3560013631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3461,by decide⟩ = (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3461_0_0j0
  · exact n3461_0_0j1
  · exact n3461_0_0j2
  · exact n3461_0_0j3
  · exact n3461_0_0j4
  · exact n3461_0_0j5
  · exact n3461_0_0j6
  · exact n3461_0_0j7
  · exact n3461_0_0j8
  · exact n3461_0_0j9
  · exact n3461_0_0j10
private theorem n3462_0_0j0 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t0
private theorem n3462_0_0j1 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t1
private theorem n3462_0_0j2 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t2
private theorem n3462_0_0j3 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t3
private theorem n3462_0_0j5 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t5
private theorem n3462_0_0j6 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3462_0_0v (fun _ => activeSpan125) n3462_0_0t6
private theorem n3462_0_0j7 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t7
private theorem n3462_0_0j8 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t8
private theorem n3462_0_0j9 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3462_0_0v (by simp) n3462_0_0t9
private theorem n3462_0_0j4 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3462_valid endpointValue3463_valid endpointPass3462_4
private theorem n3462_0_0j10 : SpanFeatureComponent (atomOwner ⟨3462,by decide⟩) 125 (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) (⟨16481997,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3462_valid endpointValue3463_valid endpointPass3462_10
theorem atomReplay3462 : Numerics.SpanFeatureBounds (atomOwner ⟨3462,by decide⟩) (atomSpan ⟨3462,by decide⟩) (atomLeft ⟨3462,by decide⟩) (atomRight ⟨3462,by decide⟩) := by
  have hs : atomSpan ⟨3462,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3462,by decide⟩ = (⟨1139220013,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3462,by decide⟩ = (⟨16481997,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3462_0_0j0
  · exact n3462_0_0j1
  · exact n3462_0_0j2
  · exact n3462_0_0j3
  · exact n3462_0_0j4
  · exact n3462_0_0j5
  · exact n3462_0_0j6
  · exact n3462_0_0j7
  · exact n3462_0_0j8
  · exact n3462_0_0j9
  · exact n3462_0_0j10
private theorem n3463_0_0j0 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t0
private theorem n3463_0_0j1 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t1
private theorem n3463_0_0j2 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t2
private theorem n3463_0_0j3 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t3
private theorem n3463_0_0j5 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t5
private theorem n3463_0_0j6 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3463_0_0v (fun _ => activeSpan125) n3463_0_0t6
private theorem n3463_0_0j7 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t7
private theorem n3463_0_0j8 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t8
private theorem n3463_0_0j9 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3463_0_0v (by simp) n3463_0_0t9
private theorem n3463_0_0j4 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3463_valid endpointValue3464_valid endpointPass3463_4
private theorem n3463_0_0j10 : SpanFeatureComponent (atomOwner ⟨3463,by decide⟩) 125 (⟨16481997,26214400,by decide,by decide⟩ : ℚ) (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3463_valid endpointValue3464_valid endpointPass3463_10
theorem atomReplay3463 : Numerics.SpanFeatureBounds (atomOwner ⟨3463,by decide⟩) (atomSpan ⟨3463,by decide⟩) (atomLeft ⟨3463,by decide⟩) (atomRight ⟨3463,by decide⟩) := by
  have hs : atomSpan ⟨3463,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3463,by decide⟩ = (⟨16481997,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3463,by decide⟩ = (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3463_0_0j0
  · exact n3463_0_0j1
  · exact n3463_0_0j2
  · exact n3463_0_0j3
  · exact n3463_0_0j4
  · exact n3463_0_0j5
  · exact n3463_0_0j6
  · exact n3463_0_0j7
  · exact n3463_0_0j8
  · exact n3463_0_0j9
  · exact n3463_0_0j10
private theorem n3464_0_0j0 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t0
private theorem n3464_0_0j1 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t1
private theorem n3464_0_0j2 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t2
private theorem n3464_0_0j3 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t3
private theorem n3464_0_0j5 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t5
private theorem n3464_0_0j6 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3464_0_0v (fun _ => activeSpan125) n3464_0_0t6
private theorem n3464_0_0j7 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t7
private theorem n3464_0_0j8 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t8
private theorem n3464_0_0j9 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3464_0_0v (by simp) n3464_0_0t9
private theorem n3464_0_0j4 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3464_valid endpointValue3465_valid endpointPass3464_4
private theorem n3464_0_0j10 : SpanFeatureComponent (atomOwner ⟨3464,by decide⟩) 125 (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3464_valid endpointValue3465_valid endpointPass3464_10
theorem atomReplay3464 : Numerics.SpanFeatureBounds (atomOwner ⟨3464,by decide⟩) (atomSpan ⟨3464,by decide⟩) (atomLeft ⟨3464,by decide⟩) (atomRight ⟨3464,by decide⟩) := by
  have hs : atomSpan ⟨3464,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3464,by decide⟩ = (⟨5696256103,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3464,by decide⟩ = (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3464_0_0j0
  · exact n3464_0_0j1
  · exact n3464_0_0j2
  · exact n3464_0_0j3
  · exact n3464_0_0j4
  · exact n3464_0_0j5
  · exact n3464_0_0j6
  · exact n3464_0_0j7
  · exact n3464_0_0j8
  · exact n3464_0_0j9
  · exact n3464_0_0j10
private theorem n3465_0_0j0 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t0
private theorem n3465_0_0j1 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t1
private theorem n3465_0_0j2 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t2
private theorem n3465_0_0j3 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t3
private theorem n3465_0_0j5 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t5
private theorem n3465_0_0j6 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3465_0_0v (fun _ => activeSpan125) n3465_0_0t6
private theorem n3465_0_0j7 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t7
private theorem n3465_0_0j8 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t8
private theorem n3465_0_0j9 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3465_0_0v (by simp) n3465_0_0t9
private theorem n3465_0_0j4 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3465_valid endpointValue3466_valid endpointPass3465_4
private theorem n3465_0_0j10 : SpanFeatureComponent (atomOwner ⟨3465,by decide⟩) 125 (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3465_valid endpointValue3466_valid endpointPass3465_10
theorem atomReplay3465 : Numerics.SpanFeatureBounds (atomOwner ⟨3465,by decide⟩) (atomSpan ⟨3465,by decide⟩) (atomLeft ⟨3465,by decide⟩) (atomRight ⟨3465,by decide⟩) := by
  have hs : atomSpan ⟨3465,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3465,by decide⟩ = (⟨3560208677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3465,by decide⟩ = (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3465_0_0j0
  · exact n3465_0_0j1
  · exact n3465_0_0j2
  · exact n3465_0_0j3
  · exact n3465_0_0j4
  · exact n3465_0_0j5
  · exact n3465_0_0j6
  · exact n3465_0_0j7
  · exact n3465_0_0j8
  · exact n3465_0_0j9
  · exact n3465_0_0j10
private theorem n3466_0_0j0 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t0
private theorem n3466_0_0j1 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t1
private theorem n3466_0_0j2 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t2
private theorem n3466_0_0j3 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t3
private theorem n3466_0_0j5 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t5
private theorem n3466_0_0j6 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3466_0_0v (fun _ => activeSpan125) n3466_0_0t6
private theorem n3466_0_0j7 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t7
private theorem n3466_0_0j8 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t8
private theorem n3466_0_0j9 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3466_0_0v (by simp) n3466_0_0t9
private theorem n3466_0_0j4 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3466_valid endpointValue3467_valid endpointPass3466_4
private theorem n3466_0_0j10 : SpanFeatureComponent (atomOwner ⟨3466,by decide⟩) 125 (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) (⟨2225191,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3466_valid endpointValue3467_valid endpointPass3466_10
theorem atomReplay3466 : Numerics.SpanFeatureBounds (atomOwner ⟨3466,by decide⟩) (atomSpan ⟨3466,by decide⟩) (atomLeft ⟨3466,by decide⟩) (atomRight ⟨3466,by decide⟩) := by
  have hs : atomSpan ⟨3466,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3466,by decide⟩ = (⟨1054891019,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3466,by decide⟩ = (⟨2225191,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3466_0_0j0
  · exact n3466_0_0j1
  · exact n3466_0_0j2
  · exact n3466_0_0j3
  · exact n3466_0_0j4
  · exact n3466_0_0j5
  · exact n3466_0_0j6
  · exact n3466_0_0j7
  · exact n3466_0_0j8
  · exact n3466_0_0j9
  · exact n3466_0_0j10
private theorem n3467_0_0j0 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t0
private theorem n3467_0_0j1 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t1
private theorem n3467_0_0j2 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t2
private theorem n3467_0_0j3 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t3
private theorem n3467_0_0j5 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t5
private theorem n3467_0_0j6 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3467_0_0v (fun _ => activeSpan125) n3467_0_0t6
private theorem n3467_0_0j7 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t7
private theorem n3467_0_0j8 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t8
private theorem n3467_0_0j9 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3467_0_0v (by simp) n3467_0_0t9
private theorem n3467_0_0j4 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3467_valid endpointValue3468_valid endpointPass3467_4
private theorem n3467_0_0j10 : SpanFeatureComponent (atomOwner ⟨3467,by decide⟩) 125 (⟨2225191,3538944,by decide,by decide⟩ : ℚ) (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3467_valid endpointValue3468_valid endpointPass3467_10
theorem atomReplay3467 : Numerics.SpanFeatureBounds (atomOwner ⟨3467,by decide⟩) (atomSpan ⟨3467,by decide⟩) (atomLeft ⟨3467,by decide⟩) (atomRight ⟨3467,by decide⟩) := by
  have hs : atomSpan ⟨3467,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3467,by decide⟩ = (⟨2225191,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3467,by decide⟩ = (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3467_0_0j0
  · exact n3467_0_0j1
  · exact n3467_0_0j2
  · exact n3467_0_0j3
  · exact n3467_0_0j4
  · exact n3467_0_0j5
  · exact n3467_0_0j6
  · exact n3467_0_0j7
  · exact n3467_0_0j8
  · exact n3467_0_0j9
  · exact n3467_0_0j10
private theorem n3468_0_0j0 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t0
private theorem n3468_0_0j1 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t1
private theorem n3468_0_0j2 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t2
private theorem n3468_0_0j3 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t3
private theorem n3468_0_0j5 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t5
private theorem n3468_0_0j6 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3468_0_0v (fun _ => activeSpan125) n3468_0_0t6
private theorem n3468_0_0j7 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t7
private theorem n3468_0_0j8 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t8
private theorem n3468_0_0j9 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3468_0_0v (by simp) n3468_0_0t9
private theorem n3468_0_0j4 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3468_valid endpointValue3469_valid endpointPass3468_4
private theorem n3468_0_0j10 : SpanFeatureComponent (atomOwner ⟨3468,by decide⟩) 125 (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) (⟨26373349,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3468_valid endpointValue3469_valid endpointPass3468_10
theorem atomReplay3468 : Numerics.SpanFeatureBounds (atomOwner ⟨3468,by decide⟩) (atomSpan ⟨3468,by decide⟩) (atomLeft ⟨3468,by decide⟩) (atomRight ⟨3468,by decide⟩) := by
  have hs : atomSpan ⟨3468,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3468,by decide⟩ = (⟨28482831271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3468,by decide⟩ = (⟨26373349,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3468_0_0j0
  · exact n3468_0_0j1
  · exact n3468_0_0j2
  · exact n3468_0_0j3
  · exact n3468_0_0j4
  · exact n3468_0_0j5
  · exact n3468_0_0j6
  · exact n3468_0_0j7
  · exact n3468_0_0j8
  · exact n3468_0_0j9
  · exact n3468_0_0j10
private theorem n3469_0_0j0 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t0
private theorem n3469_0_0j1 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t1
private theorem n3469_0_0j2 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t2
private theorem n3469_0_0j3 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t3
private theorem n3469_0_0j5 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t5
private theorem n3469_0_0j6 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3469_0_0v (fun _ => activeSpan125) n3469_0_0t6
private theorem n3469_0_0j7 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t7
private theorem n3469_0_0j8 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t8
private theorem n3469_0_0j9 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3469_0_0v (by simp) n3469_0_0t9
private theorem n3469_0_0j4 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3469_valid endpointValue3470_valid endpointPass3469_4
private theorem n3469_0_0j10 : SpanFeatureComponent (atomOwner ⟨3469,by decide⟩) 125 (⟨26373349,41943040,by decide,by decide⟩ : ℚ) (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3469_valid endpointValue3470_valid endpointPass3469_10
theorem atomReplay3469 : Numerics.SpanFeatureBounds (atomOwner ⟨3469,by decide⟩) (atomSpan ⟨3469,by decide⟩) (atomLeft ⟨3469,by decide⟩) (atomRight ⟨3469,by decide⟩) := by
  have hs : atomSpan ⟨3469,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3469,by decide⟩ = (⟨26373349,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3469,by decide⟩ = (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3469_0_0j0
  · exact n3469_0_0j1
  · exact n3469_0_0j2
  · exact n3469_0_0j3
  · exact n3469_0_0j4
  · exact n3469_0_0j5
  · exact n3469_0_0j6
  · exact n3469_0_0j7
  · exact n3469_0_0j8
  · exact n3469_0_0j9
  · exact n3469_0_0j10
private theorem n3470_0_0j0 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t0
private theorem n3470_0_0j1 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t1
private theorem n3470_0_0j2 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t2
private theorem n3470_0_0j3 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t3
private theorem n3470_0_0j5 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t5
private theorem n3470_0_0j6 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3470_0_0v (fun _ => activeSpan125) n3470_0_0t6
private theorem n3470_0_0j7 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t7
private theorem n3470_0_0j8 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t8
private theorem n3470_0_0j9 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3470_0_0v (by simp) n3470_0_0t9
private theorem n3470_0_0j4 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3470_valid endpointValue3471_valid endpointPass3470_4
private theorem n3470_0_0j10 : SpanFeatureComponent (atomOwner ⟨3470,by decide⟩) 125 (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) (⟨445062277,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3470_valid endpointValue3471_valid endpointPass3470_10
theorem atomReplay3470 : Numerics.SpanFeatureBounds (atomOwner ⟨3470,by decide⟩) (atomSpan ⟨3470,by decide⟩) (atomLeft ⟨3470,by decide⟩) (atomRight ⟨3470,by decide⟩) := by
  have hs : atomSpan ⟨3470,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3470,by decide⟩ = (⟨28483601741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3470,by decide⟩ = (⟨445062277,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3470_0_0j0
  · exact n3470_0_0j1
  · exact n3470_0_0j2
  · exact n3470_0_0j3
  · exact n3470_0_0j4
  · exact n3470_0_0j5
  · exact n3470_0_0j6
  · exact n3470_0_0j7
  · exact n3470_0_0j8
  · exact n3470_0_0j9
  · exact n3470_0_0j10
private theorem n3471_0_0j0 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t0
private theorem n3471_0_0j1 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t1
private theorem n3471_0_0j2 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t2
private theorem n3471_0_0j3 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t3
private theorem n3471_0_0j5 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t5
private theorem n3471_0_0j6 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3471_0_0v (fun _ => activeSpan125) n3471_0_0t6
private theorem n3471_0_0j7 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t7
private theorem n3471_0_0j8 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t8
private theorem n3471_0_0j9 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3471_0_0v (by simp) n3471_0_0t9
private theorem n3471_0_0j4 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3471_valid endpointValue3472_valid endpointPass3471_4
private theorem n3471_0_0j10 : SpanFeatureComponent (atomOwner ⟨3471,by decide⟩) 125 (⟨445062277,707788800,by decide,by decide⟩ : ℚ) (⟨42199065,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3471_valid endpointValue3472_valid endpointPass3471_10
theorem atomReplay3471 : Numerics.SpanFeatureBounds (atomOwner ⟨3471,by decide⟩) (atomSpan ⟨3471,by decide⟩) (atomLeft ⟨3471,by decide⟩) (atomRight ⟨3471,by decide⟩) := by
  have hs : atomSpan ⟨3471,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3471,by decide⟩ = (⟨445062277,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3471,by decide⟩ = (⟨42199065,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3471_0_0j0
  · exact n3471_0_0j1
  · exact n3471_0_0j2
  · exact n3471_0_0j3
  · exact n3471_0_0j4
  · exact n3471_0_0j5
  · exact n3471_0_0j6
  · exact n3471_0_0j7
  · exact n3471_0_0j8
  · exact n3471_0_0j9
  · exact n3471_0_0j10
private theorem n3472_0_0j0 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t0
private theorem n3472_0_0j1 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t1
private theorem n3472_0_0j2 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t2
private theorem n3472_0_0j3 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t3
private theorem n3472_0_0j5 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t5
private theorem n3472_0_0j6 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3472_0_0v (fun _ => activeSpan125) n3472_0_0t6
private theorem n3472_0_0j7 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t7
private theorem n3472_0_0j8 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t8
private theorem n3472_0_0j9 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3472_0_0v (by simp) n3472_0_0t9
private theorem n3472_0_0j4 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3472_valid endpointValue3473_valid endpointPass3472_4
private theorem n3472_0_0j10 : SpanFeatureComponent (atomOwner ⟨3472,by decide⟩) 125 (⟨42199065,67108864,by decide,by decide⟩ : ℚ) (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3472_valid endpointValue3473_valid endpointPass3472_10
theorem atomReplay3472 : Numerics.SpanFeatureBounds (atomOwner ⟨3472,by decide⟩) (atomSpan ⟨3472,by decide⟩) (atomLeft ⟨3472,by decide⟩) (atomRight ⟨3472,by decide⟩) := by
  have hs : atomSpan ⟨3472,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3472,by decide⟩ = (⟨42199065,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3472,by decide⟩ = (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3472_0_0j0
  · exact n3472_0_0j1
  · exact n3472_0_0j2
  · exact n3472_0_0j3
  · exact n3472_0_0j4
  · exact n3472_0_0j5
  · exact n3472_0_0j6
  · exact n3472_0_0j7
  · exact n3472_0_0j8
  · exact n3472_0_0j9
  · exact n3472_0_0j10
private theorem n3473_0_0j0 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t0
private theorem n3473_0_0j1 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t1
private theorem n3473_0_0j2 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t2
private theorem n3473_0_0j3 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t3
private theorem n3473_0_0j5 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t5
private theorem n3473_0_0j6 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3473_0_0v (fun _ => activeSpan125) n3473_0_0t6
private theorem n3473_0_0j7 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t7
private theorem n3473_0_0j8 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t8
private theorem n3473_0_0j9 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3473_0_0v (by simp) n3473_0_0t9
private theorem n3473_0_0j4 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3473_valid endpointValue3474_valid endpointPass3473_4
private theorem n3473_0_0j10 : SpanFeatureComponent (atomOwner ⟨3473,by decide⟩) 125 (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3473_valid endpointValue3474_valid endpointPass3473_10
theorem atomReplay3473 : Numerics.SpanFeatureBounds (atomOwner ⟨3473,by decide⟩) (atomSpan ⟨3473,by decide⟩) (atomLeft ⟨3473,by decide⟩) (atomRight ⟨3473,by decide⟩) := by
  have hs : atomSpan ⟨3473,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3473,by decide⟩ = (⟨3560593897,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3473,by decide⟩ = (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3473_0_0j0
  · exact n3473_0_0j1
  · exact n3473_0_0j2
  · exact n3473_0_0j3
  · exact n3473_0_0j4
  · exact n3473_0_0j5
  · exact n3473_0_0j6
  · exact n3473_0_0j7
  · exact n3473_0_0j8
  · exact n3473_0_0j9
  · exact n3473_0_0j10
private theorem n3474_0_0j0 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t0
private theorem n3474_0_0j1 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t1
private theorem n3474_0_0j2 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t2
private theorem n3474_0_0j3 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t3
private theorem n3474_0_0j5 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t5
private theorem n3474_0_0j6 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3474_0_0v (fun _ => activeSpan125) n3474_0_0t6
private theorem n3474_0_0j7 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t7
private theorem n3474_0_0j8 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t8
private theorem n3474_0_0j9 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3474_0_0v (by simp) n3474_0_0t9
private theorem n3474_0_0j4 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3474_valid endpointValue3475_valid endpointPass3474_4
private theorem n3474_0_0j10 : SpanFeatureComponent (atomOwner ⟨3474,by decide⟩) 125 (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) (⟨257573,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3474_valid endpointValue3475_valid endpointPass3474_10
theorem atomReplay3474 : Numerics.SpanFeatureBounds (atomOwner ⟨3474,by decide⟩) (atomSpan ⟨3474,by decide⟩) (atomLeft ⟨3474,by decide⟩) (atomRight ⟨3474,by decide⟩) := by
  have hs : atomSpan ⟨3474,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3474,by decide⟩ = (⟨1139405305,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3474,by decide⟩ = (⟨257573,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3474_0_0j0
  · exact n3474_0_0j1
  · exact n3474_0_0j2
  · exact n3474_0_0j3
  · exact n3474_0_0j4
  · exact n3474_0_0j5
  · exact n3474_0_0j6
  · exact n3474_0_0j7
  · exact n3474_0_0j8
  · exact n3474_0_0j9
  · exact n3474_0_0j10
private theorem n3475_0_0j0 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t0
private theorem n3475_0_0j1 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t1
private theorem n3475_0_0j2 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t2
private theorem n3475_0_0j3 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t3
private theorem n3475_0_0j5 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t5
private theorem n3475_0_0j6 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3475_0_0v (fun _ => activeSpan125) n3475_0_0t6
private theorem n3475_0_0j7 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t7
private theorem n3475_0_0j8 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t8
private theorem n3475_0_0j9 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3475_0_0v (by simp) n3475_0_0t9
private theorem n3475_0_0j4 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3475_valid endpointValue3476_valid endpointPass3475_4
private theorem n3475_0_0j10 : SpanFeatureComponent (atomOwner ⟨3475,by decide⟩) 125 (⟨257573,409600,by decide,by decide⟩ : ℚ) (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3475_valid endpointValue3476_valid endpointPass3475_10
theorem atomReplay3475 : Numerics.SpanFeatureBounds (atomOwner ⟨3475,by decide⟩) (atomSpan ⟨3475,by decide⟩) (atomLeft ⟨3475,by decide⟩) (atomRight ⟨3475,by decide⟩) := by
  have hs : atomSpan ⟨3475,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3475,by decide⟩ = (⟨257573,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3475,by decide⟩ = (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3475_0_0j0
  · exact n3475_0_0j1
  · exact n3475_0_0j2
  · exact n3475_0_0j3
  · exact n3475_0_0j4
  · exact n3475_0_0j5
  · exact n3475_0_0j6
  · exact n3475_0_0j7
  · exact n3475_0_0j8
  · exact n3475_0_0j9
  · exact n3475_0_0j10
private theorem n3476_0_0j0 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t0
private theorem n3476_0_0j1 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t1
private theorem n3476_0_0j2 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t2
private theorem n3476_0_0j3 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t3
private theorem n3476_0_0j5 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t5
private theorem n3476_0_0j6 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3476_0_0v (fun _ => activeSpan125) n3476_0_0t6
private theorem n3476_0_0j7 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t7
private theorem n3476_0_0j8 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t8
private theorem n3476_0_0j9 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3476_0_0v (by simp) n3476_0_0t9
private theorem n3476_0_0j4 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3476_valid endpointValue3477_valid endpointPass3476_4
private theorem n3476_0_0j10 : SpanFeatureComponent (atomOwner ⟨3476,by decide⟩) 125 (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) (⟨142431359,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3476_valid endpointValue3477_valid endpointPass3476_10
theorem atomReplay3476 : Numerics.SpanFeatureBounds (atomOwner ⟨3476,by decide⟩) (atomSpan ⟨3476,by decide⟩) (atomLeft ⟨3476,by decide⟩) (atomRight ⟨3476,by decide⟩) := by
  have hs : atomSpan ⟨3476,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3476,by decide⟩ = (⟨28485892943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3476,by decide⟩ = (⟨142431359,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3476_0_0j0
  · exact n3476_0_0j1
  · exact n3476_0_0j2
  · exact n3476_0_0j3
  · exact n3476_0_0j4
  · exact n3476_0_0j5
  · exact n3476_0_0j6
  · exact n3476_0_0j7
  · exact n3476_0_0j8
  · exact n3476_0_0j9
  · exact n3476_0_0j10
private theorem n3477_0_0j0 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t0
private theorem n3477_0_0j1 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t1
private theorem n3477_0_0j2 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t2
private theorem n3477_0_0j3 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t3
private theorem n3477_0_0j5 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t5
private theorem n3477_0_0j6 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3477_0_0v (fun _ => activeSpan125) n3477_0_0t6
private theorem n3477_0_0j7 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t7
private theorem n3477_0_0j8 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t8
private theorem n3477_0_0j9 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3477_0_0v (by simp) n3477_0_0t9
private theorem n3477_0_0j4 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3477_valid endpointValue3478_valid endpointPass3477_4
private theorem n3477_0_0j10 : SpanFeatureComponent (atomOwner ⟨3477,by decide⟩) 125 (⟨142431359,226492416,by decide,by decide⟩ : ℚ) (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3477_valid endpointValue3478_valid endpointPass3477_10
theorem atomReplay3477 : Numerics.SpanFeatureBounds (atomOwner ⟨3477,by decide⟩) (atomSpan ⟨3477,by decide⟩) (atomLeft ⟨3477,by decide⟩) (atomRight ⟨3477,by decide⟩) := by
  have hs : atomSpan ⟨3477,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3477,by decide⟩ = (⟨142431359,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3477,by decide⟩ = (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3477_0_0j0
  · exact n3477_0_0j1
  · exact n3477_0_0j2
  · exact n3477_0_0j3
  · exact n3477_0_0j4
  · exact n3477_0_0j5
  · exact n3477_0_0j6
  · exact n3477_0_0j7
  · exact n3477_0_0j8
  · exact n3477_0_0j9
  · exact n3477_0_0j10
private theorem n3478_0_0j0 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t0
private theorem n3478_0_0j1 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t1
private theorem n3478_0_0j2 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t2
private theorem n3478_0_0j3 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t3
private theorem n3478_0_0j5 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t5
private theorem n3478_0_0j6 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3478_0_0v (fun _ => activeSpan125) n3478_0_0t6
private theorem n3478_0_0j7 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t7
private theorem n3478_0_0j8 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t8
private theorem n3478_0_0j9 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3478_0_0v (by simp) n3478_0_0t9
private theorem n3478_0_0j4 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3478_valid endpointValue3479_valid endpointPass3478_4
private theorem n3478_0_0j10 : SpanFeatureComponent (atomOwner ⟨3478,by decide⟩) 125 (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) (⟨89021959,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3478_valid endpointValue3479_valid endpointPass3478_10
theorem atomReplay3478 : Numerics.SpanFeatureBounds (atomOwner ⟨3478,by decide⟩) (atomSpan ⟨3478,by decide⟩) (atomLeft ⟨3478,by decide⟩) (atomRight ⟨3478,by decide⟩) := by
  have hs : atomSpan ⟨3478,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3478,by decide⟩ = (⟨1055061103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3478,by decide⟩ = (⟨89021959,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3478_0_0j0
  · exact n3478_0_0j1
  · exact n3478_0_0j2
  · exact n3478_0_0j3
  · exact n3478_0_0j4
  · exact n3478_0_0j5
  · exact n3478_0_0j6
  · exact n3478_0_0j7
  · exact n3478_0_0j8
  · exact n3478_0_0j9
  · exact n3478_0_0j10
private theorem n3479_0_0j0 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t0
private theorem n3479_0_0j1 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t1
private theorem n3479_0_0j2 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t2
private theorem n3479_0_0j3 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t3
private theorem n3479_0_0j5 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t5
private theorem n3479_0_0j6 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3479_0_0v (fun _ => activeSpan125) n3479_0_0t6
private theorem n3479_0_0j7 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t7
private theorem n3479_0_0j8 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t8
private theorem n3479_0_0j9 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3479_0_0v (by simp) n3479_0_0t9
private theorem n3479_0_0j4 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3479_valid endpointValue3480_valid endpointPass3479_4
private theorem n3479_0_0j10 : SpanFeatureComponent (atomOwner ⟨3479,by decide⟩) 125 (⟨89021959,141557760,by decide,by decide⟩ : ℚ) (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3479_valid endpointValue3480_valid endpointPass3479_10
theorem atomReplay3479 : Numerics.SpanFeatureBounds (atomOwner ⟨3479,by decide⟩) (atomSpan ⟨3479,by decide⟩) (atomLeft ⟨3479,by decide⟩) (atomRight ⟨3479,by decide⟩) := by
  have hs : atomSpan ⟨3479,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3479,by decide⟩ = (⟨89021959,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3479,by decide⟩ = (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3479_0_0j0
  · exact n3479_0_0j1
  · exact n3479_0_0j2
  · exact n3479_0_0j3
  · exact n3479_0_0j4
  · exact n3479_0_0j5
  · exact n3479_0_0j6
  · exact n3479_0_0j7
  · exact n3479_0_0j8
  · exact n3479_0_0j9
  · exact n3479_0_0j10
private theorem n3480_0_0j0 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t0
private theorem n3480_0_0j1 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t1
private theorem n3480_0_0j2 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t2
private theorem n3480_0_0j3 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t3
private theorem n3480_0_0j5 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t5
private theorem n3480_0_0j6 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3480_0_0v (fun _ => activeSpan125) n3480_0_0t6
private theorem n3480_0_0j7 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t7
private theorem n3480_0_0j8 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t8
private theorem n3480_0_0j9 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3480_0_0v (by simp) n3480_0_0t9
private theorem n3480_0_0j4 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3480_valid endpointValue3481_valid endpointPass3480_4
private theorem n3480_0_0j10 : SpanFeatureComponent (atomOwner ⟨3480,by decide⟩) 125 (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) (⟨131887863,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3480_valid endpointValue3481_valid endpointPass3480_10
theorem atomReplay3480 : Numerics.SpanFeatureBounds (atomOwner ⟨3480,by decide⟩) (atomSpan ⟨3480,by decide⟩) (atomLeft ⟨3480,by decide⟩) (atomRight ⟨3480,by decide⟩) := by
  have hs : atomSpan ⟨3480,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3480,by decide⟩ = (⟨28487403091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3480,by decide⟩ = (⟨131887863,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3480_0_0j0
  · exact n3480_0_0j1
  · exact n3480_0_0j2
  · exact n3480_0_0j3
  · exact n3480_0_0j4
  · exact n3480_0_0j5
  · exact n3480_0_0j6
  · exact n3480_0_0j7
  · exact n3480_0_0j8
  · exact n3480_0_0j9
  · exact n3480_0_0j10
private theorem n3481_0_0j0 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t0
private theorem n3481_0_0j1 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t1
private theorem n3481_0_0j2 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t2
private theorem n3481_0_0j3 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t3
private theorem n3481_0_0j5 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t5
private theorem n3481_0_0j6 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3481_0_0v (fun _ => activeSpan125) n3481_0_0t6
private theorem n3481_0_0j7 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t7
private theorem n3481_0_0j8 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t8
private theorem n3481_0_0j9 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3481_0_0v (by simp) n3481_0_0t9
private theorem n3481_0_0j4 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3481_valid endpointValue3482_valid endpointPass3481_4
private theorem n3481_0_0j10 : SpanFeatureComponent (atomOwner ⟨3481,by decide⟩) 125 (⟨131887863,209715200,by decide,by decide⟩ : ℚ) (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3481_valid endpointValue3482_valid endpointPass3481_10
theorem atomReplay3481 : Numerics.SpanFeatureBounds (atomOwner ⟨3481,by decide⟩) (atomSpan ⟨3481,by decide⟩) (atomLeft ⟨3481,by decide⟩) (atomRight ⟨3481,by decide⟩) := by
  have hs : atomSpan ⟨3481,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3481,by decide⟩ = (⟨131887863,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3481,by decide⟩ = (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3481_0_0j0
  · exact n3481_0_0j1
  · exact n3481_0_0j2
  · exact n3481_0_0j3
  · exact n3481_0_0j4
  · exact n3481_0_0j5
  · exact n3481_0_0j6
  · exact n3481_0_0j7
  · exact n3481_0_0j8
  · exact n3481_0_0j9
  · exact n3481_0_0j10
private theorem n3482_0_0j0 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t0
private theorem n3482_0_0j1 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t1
private theorem n3482_0_0j2 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t2
private theorem n3482_0_0j3 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t3
private theorem n3482_0_0j5 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t5
private theorem n3482_0_0j6 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3482_0_0v (fun _ => activeSpan125) n3482_0_0t6
private theorem n3482_0_0j7 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t7
private theorem n3482_0_0j8 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t8
private theorem n3482_0_0j9 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3482_0_0v (by simp) n3482_0_0t9
private theorem n3482_0_0j4 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3482_valid endpointValue3483_valid endpointPass3482_4
private theorem n3482_0_0j10 : SpanFeatureComponent (atomOwner ⟨3482,by decide⟩) 125 (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) (⟨55641653,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3482_valid endpointValue3483_valid endpointPass3482_10
theorem atomReplay3482 : Numerics.SpanFeatureBounds (atomOwner ⟨3482,by decide⟩) (atomSpan ⟨3482,by decide⟩) (atomLeft ⟨3482,by decide⟩) (atomRight ⟨3482,by decide⟩) := by
  have hs : atomSpan ⟨3482,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3482,by decide⟩ = (⟨1139526113,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3482,by decide⟩ = (⟨55641653,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3482_0_0j0
  · exact n3482_0_0j1
  · exact n3482_0_0j2
  · exact n3482_0_0j3
  · exact n3482_0_0j4
  · exact n3482_0_0j5
  · exact n3482_0_0j6
  · exact n3482_0_0j7
  · exact n3482_0_0j8
  · exact n3482_0_0j9
  · exact n3482_0_0j10
private theorem n3483_0_0j0 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t0
private theorem n3483_0_0j1 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t1
private theorem n3483_0_0j2 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t2
private theorem n3483_0_0j3 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t3
private theorem n3483_0_0j5 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t5
private theorem n3483_0_0j6 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3483_0_0v (fun _ => activeSpan125) n3483_0_0t6
private theorem n3483_0_0j7 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t7
private theorem n3483_0_0j8 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t8
private theorem n3483_0_0j9 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3483_0_0v (by simp) n3483_0_0t9
private theorem n3483_0_0j4 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3483_valid endpointValue3484_valid endpointPass3483_4
private theorem n3483_0_0j10 : SpanFeatureComponent (atomOwner ⟨3483,by decide⟩) 125 (⟨55641653,88473600,by decide,by decide⟩ : ℚ) (⟨211028881,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3483_valid endpointValue3484_valid endpointPass3483_10
theorem atomReplay3483 : Numerics.SpanFeatureBounds (atomOwner ⟨3483,by decide⟩) (atomSpan ⟨3483,by decide⟩) (atomLeft ⟨3483,by decide⟩) (atomRight ⟨3483,by decide⟩) := by
  have hs : atomSpan ⟨3483,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3483,by decide⟩ = (⟨55641653,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3483,by decide⟩ = (⟨211028881,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3483_0_0j0
  · exact n3483_0_0j1
  · exact n3483_0_0j2
  · exact n3483_0_0j3
  · exact n3483_0_0j4
  · exact n3483_0_0j5
  · exact n3483_0_0j6
  · exact n3483_0_0j7
  · exact n3483_0_0j8
  · exact n3483_0_0j9
  · exact n3483_0_0j10
private theorem n3484_0_0j0 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t0
private theorem n3484_0_0j1 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t1
private theorem n3484_0_0j2 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t2
private theorem n3484_0_0j3 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t3
private theorem n3484_0_0j5 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t5
private theorem n3484_0_0j6 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3484_0_0v (fun _ => activeSpan125) n3484_0_0t6
private theorem n3484_0_0j7 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t7
private theorem n3484_0_0j8 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t8
private theorem n3484_0_0j9 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3484_0_0v (by simp) n3484_0_0t9
private theorem n3484_0_0j4 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3484_valid endpointValue3485_valid endpointPass3484_4
private theorem n3484_0_0j10 : SpanFeatureComponent (atomOwner ⟨3484,by decide⟩) 125 (⟨211028881,335544320,by decide,by decide⟩ : ℚ) (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3484_valid endpointValue3485_valid endpointPass3484_10
theorem atomReplay3484 : Numerics.SpanFeatureBounds (atomOwner ⟨3484,by decide⟩) (atomSpan ⟨3484,by decide⟩) (atomLeft ⟨3484,by decide⟩) (atomRight ⟨3484,by decide⟩) := by
  have hs : atomSpan ⟨3484,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3484,by decide⟩ = (⟨211028881,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3484,by decide⟩ = (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3484_0_0j0
  · exact n3484_0_0j1
  · exact n3484_0_0j2
  · exact n3484_0_0j3
  · exact n3484_0_0j4
  · exact n3484_0_0j5
  · exact n3484_0_0j6
  · exact n3484_0_0j7
  · exact n3484_0_0j8
  · exact n3484_0_0j9
  · exact n3484_0_0j10
private theorem n3485_0_0j0 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t0
private theorem n3485_0_0j1 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t1
private theorem n3485_0_0j2 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t2
private theorem n3485_0_0j3 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t3
private theorem n3485_0_0j5 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t5
private theorem n3485_0_0j6 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3485_0_0v (fun _ => activeSpan125) n3485_0_0t6
private theorem n3485_0_0j7 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t7
private theorem n3485_0_0j8 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t8
private theorem n3485_0_0j9 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3485_0_0v (by simp) n3485_0_0t9
private theorem n3485_0_0j4 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3485_valid endpointValue3486_valid endpointPass3485_4
private theorem n3485_0_0j10 : SpanFeatureComponent (atomOwner ⟨3485,by decide⟩) 125 (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3485_valid endpointValue3486_valid endpointPass3485_10
theorem atomReplay3485 : Numerics.SpanFeatureBounds (atomOwner ⟨3485,by decide⟩) (atomSpan ⟨3485,by decide⟩) (atomLeft ⟨3485,by decide⟩) (atomRight ⟨3485,by decide⟩) := by
  have hs : atomSpan ⟨3485,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3485,by decide⟩ = (⟨3561158827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3485,by decide⟩ = (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3485_0_0j0
  · exact n3485_0_0j1
  · exact n3485_0_0j2
  · exact n3485_0_0j3
  · exact n3485_0_0j4
  · exact n3485_0_0j5
  · exact n3485_0_0j6
  · exact n3485_0_0j7
  · exact n3485_0_0j8
  · exact n3485_0_0j9
  · exact n3485_0_0j10
private theorem n3486_0_0j0 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t0
private theorem n3486_0_0j1 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t1
private theorem n3486_0_0j2 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t2
private theorem n3486_0_0j3 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t3
private theorem n3486_0_0j5 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t5
private theorem n3486_0_0j6 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3486_0_0v (fun _ => activeSpan125) n3486_0_0t6
private theorem n3486_0_0j7 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t7
private theorem n3486_0_0j8 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t8
private theorem n3486_0_0j9 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3486_0_0v (by simp) n3486_0_0t9
private theorem n3486_0_0j4 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3486_valid endpointValue3487_valid endpointPass3486_4
private theorem n3486_0_0j10 : SpanFeatureComponent (atomOwner ⟨3486,by decide⟩) 125 (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) (⟨659491,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3486_valid endpointValue3487_valid endpointPass3486_10
theorem atomReplay3486 : Numerics.SpanFeatureBounds (atomOwner ⟨3486,by decide⟩) (atomSpan ⟨3486,by decide⟩) (atomLeft ⟨3486,by decide⟩) (atomRight ⟨3486,by decide⟩) := by
  have hs : atomSpan ⟨3486,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3486,by decide⟩ = (⟨28489641373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3486,by decide⟩ = (⟨659491,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3486_0_0j0
  · exact n3486_0_0j1
  · exact n3486_0_0j2
  · exact n3486_0_0j3
  · exact n3486_0_0j4
  · exact n3486_0_0j5
  · exact n3486_0_0j6
  · exact n3486_0_0j7
  · exact n3486_0_0j8
  · exact n3486_0_0j9
  · exact n3486_0_0j10
private theorem n3487_0_0j0 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t0
private theorem n3487_0_0j1 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t1
private theorem n3487_0_0j2 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t2
private theorem n3487_0_0j3 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t3
private theorem n3487_0_0j5 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t5
private theorem n3487_0_0j6 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3487_0_0v (fun _ => activeSpan125) n3487_0_0t6
private theorem n3487_0_0j7 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t7
private theorem n3487_0_0j8 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t8
private theorem n3487_0_0j9 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3487_0_0v (by simp) n3487_0_0t9
private theorem n3487_0_0j4 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3487_valid endpointValue3488_valid endpointPass3487_4
private theorem n3487_0_0j10 : SpanFeatureComponent (atomOwner ⟨3487,by decide⟩) 125 (⟨659491,1048576,by decide,by decide⟩ : ℚ) (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3487_valid endpointValue3488_valid endpointPass3487_10
theorem atomReplay3487 : Numerics.SpanFeatureBounds (atomOwner ⟨3487,by decide⟩) (atomSpan ⟨3487,by decide⟩) (atomLeft ⟨3487,by decide⟩) (atomRight ⟨3487,by decide⟩) := by
  have hs : atomSpan ⟨3487,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3487,by decide⟩ = (⟨659491,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3487,by decide⟩ = (⟨28490380091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3487_0_0j0
  · exact n3487_0_0j1
  · exact n3487_0_0j2
  · exact n3487_0_0j3
  · exact n3487_0_0j4
  · exact n3487_0_0j5
  · exact n3487_0_0j6
  · exact n3487_0_0j7
  · exact n3487_0_0j8
  · exact n3487_0_0j9
  · exact n3487_0_0j10

theorem replayPart108 : CoversIndices AtomReplayed 3456 3488 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3456 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3456
  · intro h
    exact atomReplay3457
  · intro h
    exact atomReplay3458
  · intro h
    exact atomReplay3459
  · intro h
    exact atomReplay3460
  · intro h
    exact atomReplay3461
  · intro h
    exact atomReplay3462
  · intro h
    exact atomReplay3463
  · intro h
    exact atomReplay3464
  · intro h
    exact atomReplay3465
  · intro h
    exact atomReplay3466
  · intro h
    exact atomReplay3467
  · intro h
    exact atomReplay3468
  · intro h
    exact atomReplay3469
  · intro h
    exact atomReplay3470
  · intro h
    exact atomReplay3471
  · intro h
    exact atomReplay3472
  · intro h
    exact atomReplay3473
  · intro h
    exact atomReplay3474
  · intro h
    exact atomReplay3475
  · intro h
    exact atomReplay3476
  · intro h
    exact atomReplay3477
  · intro h
    exact atomReplay3478
  · intro h
    exact atomReplay3479
  · intro h
    exact atomReplay3480
  · intro h
    exact atomReplay3481
  · intro h
    exact atomReplay3482
  · intro h
    exact atomReplay3483
  · intro h
    exact atomReplay3484
  · intro h
    exact atomReplay3485
  · intro h
    exact atomReplay3486
  · intro h
    exact atomReplay3487
end Frankl.CertificateFeature
