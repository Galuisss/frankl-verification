import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part282
import Frankl.CertificateFeatureReplay.Part280
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9024_0_0j0 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t0
private theorem n9024_0_0j1 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t1
private theorem n9024_0_0j2 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t2
private theorem n9024_0_0j3 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t3
private theorem n9024_0_0j5 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t5
private theorem n9024_0_0j6 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9024_0_0v (fun _ => activeSpan134) n9024_0_0t6
private theorem n9024_0_0j7 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t7
private theorem n9024_0_0j8 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t8
private theorem n9024_0_0j9 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9024_0_0v (by simp) n9024_0_0t9
private theorem n9024_0_0j4 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9024_valid endpointValue9025_valid endpointPass9024_4
private theorem n9024_0_0j10 : SpanFeatureComponent (atomOwner ⟨9024,by decide⟩) 134 (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) (⟨3532329,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9024_valid endpointValue9025_valid endpointPass9024_10
theorem atomReplay9024 : Numerics.SpanFeatureBounds (atomOwner ⟨9024,by decide⟩) (atomSpan ⟨9024,by decide⟩) (atomLeft ⟨9024,by decide⟩) (atomRight ⟨9024,by decide⟩) := by
  have hs : atomSpan ⟨9024,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9024,by decide⟩ = (⟨30518932069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9024,by decide⟩ = (⟨3532329,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9024_0_0j0
  · exact n9024_0_0j1
  · exact n9024_0_0j2
  · exact n9024_0_0j3
  · exact n9024_0_0j4
  · exact n9024_0_0j5
  · exact n9024_0_0j6
  · exact n9024_0_0j7
  · exact n9024_0_0j8
  · exact n9024_0_0j9
  · exact n9024_0_0j10
private theorem n9025_0_0j0 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t0
private theorem n9025_0_0j1 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t1
private theorem n9025_0_0j2 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t2
private theorem n9025_0_0j3 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t3
private theorem n9025_0_0j5 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t5
private theorem n9025_0_0j6 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9025_0_0v (fun _ => activeSpan134) n9025_0_0t6
private theorem n9025_0_0j7 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t7
private theorem n9025_0_0j8 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t8
private theorem n9025_0_0j9 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9025_0_0v (by simp) n9025_0_0t9
private theorem n9025_0_0j4 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9025_valid endpointValue9026_valid endpointPass9025_4
private theorem n9025_0_0j10 : SpanFeatureComponent (atomOwner ⟨9025,by decide⟩) 134 (⟨3532329,5242880,by decide,by decide⟩ : ℚ) (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9025_valid endpointValue9026_valid endpointPass9025_10
theorem atomReplay9025 : Numerics.SpanFeatureBounds (atomOwner ⟨9025,by decide⟩) (atomSpan ⟨9025,by decide⟩) (atomLeft ⟨9025,by decide⟩) (atomRight ⟨9025,by decide⟩) := by
  have hs : atomSpan ⟨9025,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9025,by decide⟩ = (⟨3532329,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9025,by decide⟩ = (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9025_0_0j0
  · exact n9025_0_0j1
  · exact n9025_0_0j2
  · exact n9025_0_0j3
  · exact n9025_0_0j4
  · exact n9025_0_0j5
  · exact n9025_0_0j6
  · exact n9025_0_0j7
  · exact n9025_0_0j8
  · exact n9025_0_0j9
  · exact n9025_0_0j10
private theorem n9026_0_0j0 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t0
private theorem n9026_0_0j1 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t1
private theorem n9026_0_0j2 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t2
private theorem n9026_0_0j3 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t3
private theorem n9026_0_0j5 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t5
private theorem n9026_0_0j6 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9026_0_0v (fun _ => activeSpan134) n9026_0_0t6
private theorem n9026_0_0j7 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t7
private theorem n9026_0_0j8 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t8
private theorem n9026_0_0j9 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9026_0_0v (by simp) n9026_0_0t9
private theorem n9026_0_0j4 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9026_valid endpointValue9027_valid endpointPass9026_4
private theorem n9026_0_0j10 : SpanFeatureComponent (atomOwner ⟨9026,by decide⟩) 134 (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9026_valid endpointValue9027_valid endpointPass9026_10
theorem atomReplay9026 : Numerics.SpanFeatureBounds (atomOwner ⟨9026,by decide⟩) (atomSpan ⟨9026,by decide⟩) (atomLeft ⟨9026,by decide⟩) (atomRight ⟨9026,by decide⟩) := by
  have hs : atomSpan ⟨9026,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9026,by decide⟩ = (⟨30519712259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9026,by decide⟩ = (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9026_0_0j0
  · exact n9026_0_0j1
  · exact n9026_0_0j2
  · exact n9026_0_0j3
  · exact n9026_0_0j4
  · exact n9026_0_0j5
  · exact n9026_0_0j6
  · exact n9026_0_0j7
  · exact n9026_0_0j8
  · exact n9026_0_0j9
  · exact n9026_0_0j10
private theorem n9027_0_0j0 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t0
private theorem n9027_0_0j1 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t1
private theorem n9027_0_0j2 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t2
private theorem n9027_0_0j3 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t3
private theorem n9027_0_0j5 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t5
private theorem n9027_0_0j6 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9027_0_0v (fun _ => activeSpan134) n9027_0_0t6
private theorem n9027_0_0j7 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t7
private theorem n9027_0_0j8 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t8
private theorem n9027_0_0j9 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9027_0_0v (by simp) n9027_0_0t9
private theorem n9027_0_0j4 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9027_valid endpointValue9028_valid endpointPass9027_4
private theorem n9027_0_0j10 : SpanFeatureComponent (atomOwner ⟨9027,by decide⟩) 134 (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9027_valid endpointValue9028_valid endpointPass9027_10
theorem atomReplay9027 : Numerics.SpanFeatureBounds (atomOwner ⟨9027,by decide⟩) (atomSpan ⟨9027,by decide⟩) (atomLeft ⟨9027,by decide⟩) (atomRight ⟨9027,by decide⟩) := by
  have hs : atomSpan ⟨9027,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9027,by decide⟩ = (⟨763002529,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9027,by decide⟩ = (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9027_0_0j0
  · exact n9027_0_0j1
  · exact n9027_0_0j2
  · exact n9027_0_0j3
  · exact n9027_0_0j4
  · exact n9027_0_0j5
  · exact n9027_0_0j6
  · exact n9027_0_0j7
  · exact n9027_0_0j8
  · exact n9027_0_0j9
  · exact n9027_0_0j10
private theorem n9028_0_0j0 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t0
private theorem n9028_0_0j1 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t1
private theorem n9028_0_0j2 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t2
private theorem n9028_0_0j3 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t3
private theorem n9028_0_0j5 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t5
private theorem n9028_0_0j6 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9028_0_0v (fun _ => activeSpan134) n9028_0_0t6
private theorem n9028_0_0j7 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t7
private theorem n9028_0_0j8 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t8
private theorem n9028_0_0j9 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9028_0_0v (by simp) n9028_0_0t9
private theorem n9028_0_0j4 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9028_valid endpointValue9029_valid endpointPass9028_4
private theorem n9028_0_0j10 : SpanFeatureComponent (atomOwner ⟨9028,by decide⟩) 134 (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) (⟨59611087,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9028_valid endpointValue9029_valid endpointPass9028_10
theorem atomReplay9028 : Numerics.SpanFeatureBounds (atomOwner ⟨9028,by decide⟩) (atomSpan ⟨9028,by decide⟩) (atomLeft ⟨9028,by decide⟩) (atomRight ⟨9028,by decide⟩) := by
  have hs : atomSpan ⟨9028,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9028,by decide⟩ = (⟨1130388491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9028,by decide⟩ = (⟨59611087,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9028_0_0j0
  · exact n9028_0_0j1
  · exact n9028_0_0j2
  · exact n9028_0_0j3
  · exact n9028_0_0j4
  · exact n9028_0_0j5
  · exact n9028_0_0j6
  · exact n9028_0_0j7
  · exact n9028_0_0j8
  · exact n9028_0_0j9
  · exact n9028_0_0j10
private theorem n9029_0_0j0 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t0
private theorem n9029_0_0j1 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t1
private theorem n9029_0_0j2 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t2
private theorem n9029_0_0j3 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t3
private theorem n9029_0_0j5 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t5
private theorem n9029_0_0j6 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9029_0_0v (fun _ => activeSpan134) n9029_0_0t6
private theorem n9029_0_0j7 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t7
private theorem n9029_0_0j8 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t8
private theorem n9029_0_0j9 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9029_0_0v (by simp) n9029_0_0t9
private theorem n9029_0_0j4 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9029_valid endpointValue9030_valid endpointPass9029_4
private theorem n9029_0_0j10 : SpanFeatureComponent (atomOwner ⟨9029,by decide⟩) 134 (⟨59611087,88473600,by decide,by decide⟩ : ℚ) (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9029_valid endpointValue9030_valid endpointPass9029_10
theorem atomReplay9029 : Numerics.SpanFeatureBounds (atomOwner ⟨9029,by decide⟩) (atomSpan ⟨9029,by decide⟩) (atomLeft ⟨9029,by decide⟩) (atomRight ⟨9029,by decide⟩) := by
  have hs : atomSpan ⟨9029,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9029,by decide⟩ = (⟨59611087,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9029,by decide⟩ = (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9029_0_0j0
  · exact n9029_0_0j1
  · exact n9029_0_0j2
  · exact n9029_0_0j3
  · exact n9029_0_0j4
  · exact n9029_0_0j5
  · exact n9029_0_0j6
  · exact n9029_0_0j7
  · exact n9029_0_0j8
  · exact n9029_0_0j9
  · exact n9029_0_0j10
private theorem n9030_0_0j0 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t0
private theorem n9030_0_0j1 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t1
private theorem n9030_0_0j2 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t2
private theorem n9030_0_0j3 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t3
private theorem n9030_0_0j5 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t5
private theorem n9030_0_0j6 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9030_0_0v (fun _ => activeSpan134) n9030_0_0t6
private theorem n9030_0_0j7 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t7
private theorem n9030_0_0j8 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t8
private theorem n9030_0_0j9 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9030_0_0v (by simp) n9030_0_0t9
private theorem n9030_0_0j4 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9030_valid endpointValue9031_valid endpointPass9030_4
private theorem n9030_0_0j10 : SpanFeatureComponent (atomOwner ⟨9030,by decide⟩) 134 (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) (⟨141303929,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9030_valid endpointValue9031_valid endpointPass9030_10
theorem atomReplay9030 : Numerics.SpanFeatureBounds (atomOwner ⟨9030,by decide⟩) (atomSpan ⟨9030,by decide⟩) (atomLeft ⟨9030,by decide⟩) (atomRight ⟨9030,by decide⟩) := by
  have hs : atomSpan ⟨9030,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9030,by decide⟩ = (⟨6104252603,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9030,by decide⟩ = (⟨141303929,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9030_0_0j0
  · exact n9030_0_0j1
  · exact n9030_0_0j2
  · exact n9030_0_0j3
  · exact n9030_0_0j4
  · exact n9030_0_0j5
  · exact n9030_0_0j6
  · exact n9030_0_0j7
  · exact n9030_0_0j8
  · exact n9030_0_0j9
  · exact n9030_0_0j10
private theorem n9031_0_0j0 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t0
private theorem n9031_0_0j1 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t1
private theorem n9031_0_0j2 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t2
private theorem n9031_0_0j3 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t3
private theorem n9031_0_0j5 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t5
private theorem n9031_0_0j6 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9031_0_0v (fun _ => activeSpan134) n9031_0_0t6
private theorem n9031_0_0j7 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t7
private theorem n9031_0_0j8 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t8
private theorem n9031_0_0j9 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9031_0_0v (by simp) n9031_0_0t9
private theorem n9031_0_0j4 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9031_valid endpointValue9032_valid endpointPass9031_4
private theorem n9031_0_0j10 : SpanFeatureComponent (atomOwner ⟨9031,by decide⟩) 134 (⟨141303929,209715200,by decide,by decide⟩ : ℚ) (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9031_valid endpointValue9032_valid endpointPass9031_10
theorem atomReplay9031 : Numerics.SpanFeatureBounds (atomOwner ⟨9031,by decide⟩) (atomSpan ⟨9031,by decide⟩) (atomLeft ⟨9031,by decide⟩) (atomRight ⟨9031,by decide⟩) := by
  have hs : atomSpan ⟨9031,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9031,by decide⟩ = (⟨141303929,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9031,by decide⟩ = (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9031_0_0j0
  · exact n9031_0_0j1
  · exact n9031_0_0j2
  · exact n9031_0_0j3
  · exact n9031_0_0j4
  · exact n9031_0_0j5
  · exact n9031_0_0j6
  · exact n9031_0_0j7
  · exact n9031_0_0j8
  · exact n9031_0_0j9
  · exact n9031_0_0j10
private theorem n9032_0_0j0 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t0
private theorem n9032_0_0j1 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t1
private theorem n9032_0_0j2 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t2
private theorem n9032_0_0j3 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t3
private theorem n9032_0_0j5 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t5
private theorem n9032_0_0j6 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9032_0_0v (fun _ => activeSpan134) n9032_0_0t6
private theorem n9032_0_0j7 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t7
private theorem n9032_0_0j8 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t8
private theorem n9032_0_0j9 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9032_0_0v (by simp) n9032_0_0t9
private theorem n9032_0_0j4 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9032_valid endpointValue9033_valid endpointPass9032_4
private theorem n9032_0_0j10 : SpanFeatureComponent (atomOwner ⟨9032,by decide⟩) 134 (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) (⟨476912773,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9032_valid endpointValue9033_valid endpointPass9032_10
theorem atomReplay9032 : Numerics.SpanFeatureBounds (atomOwner ⟨9032,by decide⟩) (atomSpan ⟨9032,by decide⟩) (atomLeft ⟨9032,by decide⟩) (atomRight ⟨9032,by decide⟩) := by
  have hs : atomSpan ⟨9032,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9032,by decide⟩ = (⟨6104406697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9032,by decide⟩ = (⟨476912773,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9032_0_0j0
  · exact n9032_0_0j1
  · exact n9032_0_0j2
  · exact n9032_0_0j3
  · exact n9032_0_0j4
  · exact n9032_0_0j5
  · exact n9032_0_0j6
  · exact n9032_0_0j7
  · exact n9032_0_0j8
  · exact n9032_0_0j9
  · exact n9032_0_0j10
private theorem n9033_0_0j0 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t0
private theorem n9033_0_0j1 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t1
private theorem n9033_0_0j2 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t2
private theorem n9033_0_0j3 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t3
private theorem n9033_0_0j5 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t5
private theorem n9033_0_0j6 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9033_0_0v (fun _ => activeSpan134) n9033_0_0t6
private theorem n9033_0_0j7 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t7
private theorem n9033_0_0j8 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t8
private theorem n9033_0_0j9 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9033_0_0v (by simp) n9033_0_0t9
private theorem n9033_0_0j4 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9033_valid endpointValue9034_valid endpointPass9033_4
private theorem n9033_0_0j10 : SpanFeatureComponent (atomOwner ⟨9033,by decide⟩) 134 (⟨476912773,707788800,by decide,by decide⟩ : ℚ) (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9033_valid endpointValue9034_valid endpointPass9033_10
theorem atomReplay9033 : Numerics.SpanFeatureBounds (atomOwner ⟨9033,by decide⟩) (atomSpan ⟨9033,by decide⟩) (atomLeft ⟨9033,by decide⟩) (atomRight ⟨9033,by decide⟩) := by
  have hs : atomSpan ⟨9033,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9033,by decide⟩ = (⟨476912773,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9033,by decide⟩ = (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9033_0_0j0
  · exact n9033_0_0j1
  · exact n9033_0_0j2
  · exact n9033_0_0j3
  · exact n9033_0_0j4
  · exact n9033_0_0j5
  · exact n9033_0_0j6
  · exact n9033_0_0j7
  · exact n9033_0_0j8
  · exact n9033_0_0j9
  · exact n9033_0_0j10
private theorem n9034_0_0j0 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t0
private theorem n9034_0_0j1 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t1
private theorem n9034_0_0j2 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t2
private theorem n9034_0_0j3 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t3
private theorem n9034_0_0j5 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t5
private theorem n9034_0_0j6 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9034_0_0v (fun _ => activeSpan134) n9034_0_0t6
private theorem n9034_0_0j7 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t7
private theorem n9034_0_0j8 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t8
private theorem n9034_0_0j9 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9034_0_0v (by simp) n9034_0_0t9
private theorem n9034_0_0j4 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9034_valid endpointValue9035_valid endpointPass9034_4
private theorem n9034_0_0j10 : SpanFeatureComponent (atomOwner ⟨9034,by decide⟩) 134 (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9034_valid endpointValue9035_valid endpointPass9034_10
theorem atomReplay9034 : Numerics.SpanFeatureBounds (atomOwner ⟨9034,by decide⟩) (atomSpan ⟨9034,by decide⟩) (atomLeft ⟨9034,by decide⟩) (atomRight ⟨9034,by decide⟩) := by
  have hs : atomSpan ⟨9034,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9034,by decide⟩ = (⟨1130474097,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9034,by decide⟩ = (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9034_0_0j0
  · exact n9034_0_0j1
  · exact n9034_0_0j2
  · exact n9034_0_0j3
  · exact n9034_0_0j4
  · exact n9034_0_0j5
  · exact n9034_0_0j6
  · exact n9034_0_0j7
  · exact n9034_0_0j8
  · exact n9034_0_0j9
  · exact n9034_0_0j10
private theorem n9035_0_0j0 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t0
private theorem n9035_0_0j1 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t1
private theorem n9035_0_0j2 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t2
private theorem n9035_0_0j3 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t3
private theorem n9035_0_0j5 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t5
private theorem n9035_0_0j6 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9035_0_0v (fun _ => activeSpan134) n9035_0_0t6
private theorem n9035_0_0j7 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t7
private theorem n9035_0_0j8 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t8
private theorem n9035_0_0j9 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9035_0_0v (by simp) n9035_0_0t9
private theorem n9035_0_0j4 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9035_valid endpointValue9036_valid endpointPass9035_4
private theorem n9035_0_0j10 : SpanFeatureComponent (atomOwner ⟨9035,by decide⟩) 134 (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9035_valid endpointValue9036_valid endpointPass9035_10
theorem atomReplay9035 : Numerics.SpanFeatureBounds (atomOwner ⟨9035,by decide⟩) (atomSpan ⟨9035,by decide⟩) (atomLeft ⟨9035,by decide⟩) (atomRight ⟨9035,by decide⟩) := by
  have hs : atomSpan ⟨9035,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9035,by decide⟩ = (⟨763079573,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9035,by decide⟩ = (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9035_0_0j0
  · exact n9035_0_0j1
  · exact n9035_0_0j2
  · exact n9035_0_0j3
  · exact n9035_0_0j4
  · exact n9035_0_0j5
  · exact n9035_0_0j6
  · exact n9035_0_0j7
  · exact n9035_0_0j8
  · exact n9035_0_0j9
  · exact n9035_0_0j10
private theorem n9036_0_0j0 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t0
private theorem n9036_0_0j1 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t1
private theorem n9036_0_0j2 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t2
private theorem n9036_0_0j3 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t3
private theorem n9036_0_0j5 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t5
private theorem n9036_0_0j6 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9036_0_0v (fun _ => activeSpan134) n9036_0_0t6
private theorem n9036_0_0j7 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t7
private theorem n9036_0_0j8 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t8
private theorem n9036_0_0j9 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9036_0_0v (by simp) n9036_0_0t9
private theorem n9036_0_0j4 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9036_valid endpointValue9037_valid endpointPass9036_4
private theorem n9036_0_0j10 : SpanFeatureComponent (atomOwner ⟨9036,by decide⟩) 134 (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) (⟨55201,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9036_valid endpointValue9037_valid endpointPass9036_10
theorem atomReplay9036 : Numerics.SpanFeatureBounds (atomOwner ⟨9036,by decide⟩) (atomSpan ⟨9036,by decide⟩) (atomLeft ⟨9036,by decide⟩) (atomRight ⟨9036,by decide⟩) := by
  have hs : atomSpan ⟨9036,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9036,by decide⟩ = (⟨30523564369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9036,by decide⟩ = (⟨55201,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9036_0_0j0
  · exact n9036_0_0j1
  · exact n9036_0_0j2
  · exact n9036_0_0j3
  · exact n9036_0_0j4
  · exact n9036_0_0j5
  · exact n9036_0_0j6
  · exact n9036_0_0j7
  · exact n9036_0_0j8
  · exact n9036_0_0j9
  · exact n9036_0_0j10
private theorem n9037_0_0j0 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t0
private theorem n9037_0_0j1 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t1
private theorem n9037_0_0j2 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t2
private theorem n9037_0_0j3 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t3
private theorem n9037_0_0j5 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t5
private theorem n9037_0_0j6 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9037_0_0v (fun _ => activeSpan134) n9037_0_0t6
private theorem n9037_0_0j7 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t7
private theorem n9037_0_0j8 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t8
private theorem n9037_0_0j9 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9037_0_0v (by simp) n9037_0_0t9
private theorem n9037_0_0j4 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9037_valid endpointValue9038_valid endpointPass9037_4
private theorem n9037_0_0j10 : SpanFeatureComponent (atomOwner ⟨9037,by decide⟩) 134 (⟨55201,81920,by decide,by decide⟩ : ℚ) (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9037_valid endpointValue9038_valid endpointPass9037_10
theorem atomReplay9037 : Numerics.SpanFeatureBounds (atomOwner ⟨9037,by decide⟩) (atomSpan ⟨9037,by decide⟩) (atomLeft ⟨9037,by decide⟩) (atomRight ⟨9037,by decide⟩) := by
  have hs : atomSpan ⟨9037,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9037,by decide⟩ = (⟨55201,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9037,by decide⟩ = (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9037_0_0j0
  · exact n9037_0_0j1
  · exact n9037_0_0j2
  · exact n9037_0_0j3
  · exact n9037_0_0j4
  · exact n9037_0_0j5
  · exact n9037_0_0j6
  · exact n9037_0_0j7
  · exact n9037_0_0j8
  · exact n9037_0_0j9
  · exact n9037_0_0j10
private theorem n9038_0_0j0 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t0
private theorem n9038_0_0j1 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t1
private theorem n9038_0_0j2 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t2
private theorem n9038_0_0j3 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t3
private theorem n9038_0_0j5 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t5
private theorem n9038_0_0j6 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9038_0_0v (fun _ => activeSpan134) n9038_0_0t6
private theorem n9038_0_0j7 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t7
private theorem n9038_0_0j8 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t8
private theorem n9038_0_0j9 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9038_0_0v (by simp) n9038_0_0t9
private theorem n9038_0_0j4 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9038_valid endpointValue9039_valid endpointPass9038_4
private theorem n9038_0_0j10 : SpanFeatureComponent (atomOwner ⟨9038,by decide⟩) 134 (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9038_valid endpointValue9039_valid endpointPass9038_10
theorem atomReplay9038 : Numerics.SpanFeatureBounds (atomOwner ⟨9038,by decide⟩) (atomSpan ⟨9038,by decide⟩) (atomLeft ⟨9038,by decide⟩) (atomRight ⟨9038,by decide⟩) := by
  have hs : atomSpan ⟨9038,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9038,by decide⟩ = (⟨30524324687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9038,by decide⟩ = (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9038_0_0j0
  · exact n9038_0_0j1
  · exact n9038_0_0j2
  · exact n9038_0_0j3
  · exact n9038_0_0j4
  · exact n9038_0_0j5
  · exact n9038_0_0j6
  · exact n9038_0_0j7
  · exact n9038_0_0j8
  · exact n9038_0_0j9
  · exact n9038_0_0j10
private theorem n9039_0_0j0 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t0
private theorem n9039_0_0j1 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t1
private theorem n9039_0_0j2 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t2
private theorem n9039_0_0j3 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t3
private theorem n9039_0_0j5 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t5
private theorem n9039_0_0j6 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9039_0_0v (fun _ => activeSpan134) n9039_0_0t6
private theorem n9039_0_0j7 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t7
private theorem n9039_0_0j8 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t8
private theorem n9039_0_0j9 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9039_0_0v (by simp) n9039_0_0t9
private theorem n9039_0_0j4 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9039_valid endpointValue9040_valid endpointPass9039_4
private theorem n9039_0_0j10 : SpanFeatureComponent (atomOwner ⟨9039,by decide⟩) 134 (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) (⟨45222343,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9039_valid endpointValue9040_valid endpointPass9039_10
theorem atomReplay9039 : Numerics.SpanFeatureBounds (atomOwner ⟨9039,by decide⟩) (atomSpan ⟨9039,by decide⟩) (atomLeft ⟨9039,by decide⟩) (atomRight ⟨9039,by decide⟩) := by
  have hs : atomSpan ⟨9039,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9039,by decide⟩ = (⟨3815587943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9039,by decide⟩ = (⟨45222343,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9039_0_0j0
  · exact n9039_0_0j1
  · exact n9039_0_0j2
  · exact n9039_0_0j3
  · exact n9039_0_0j4
  · exact n9039_0_0j5
  · exact n9039_0_0j6
  · exact n9039_0_0j7
  · exact n9039_0_0j8
  · exact n9039_0_0j9
  · exact n9039_0_0j10
private theorem n9040_0_0j0 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t0
private theorem n9040_0_0j1 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t1
private theorem n9040_0_0j2 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t2
private theorem n9040_0_0j3 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t3
private theorem n9040_0_0j5 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t5
private theorem n9040_0_0j6 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9040_0_0v (fun _ => activeSpan134) n9040_0_0t6
private theorem n9040_0_0j7 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t7
private theorem n9040_0_0j8 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t8
private theorem n9040_0_0j9 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9040_0_0v (by simp) n9040_0_0t9
private theorem n9040_0_0j4 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9040_valid endpointValue9041_valid endpointPass9040_4
private theorem n9040_0_0j10 : SpanFeatureComponent (atomOwner ⟨9040,by decide⟩) 134 (⟨45222343,67108864,by decide,by decide⟩ : ℚ) (⟨476960291,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9040_valid endpointValue9041_valid endpointPass9040_10
theorem atomReplay9040 : Numerics.SpanFeatureBounds (atomOwner ⟨9040,by decide⟩) (atomSpan ⟨9040,by decide⟩) (atomLeft ⟨9040,by decide⟩) (atomRight ⟨9040,by decide⟩) := by
  have hs : atomSpan ⟨9040,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9040,by decide⟩ = (⟨45222343,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9040,by decide⟩ = (⟨476960291,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9040_0_0j0
  · exact n9040_0_0j1
  · exact n9040_0_0j2
  · exact n9040_0_0j3
  · exact n9040_0_0j4
  · exact n9040_0_0j5
  · exact n9040_0_0j6
  · exact n9040_0_0j7
  · exact n9040_0_0j8
  · exact n9040_0_0j9
  · exact n9040_0_0j10
private theorem n9041_0_0j0 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t0
private theorem n9041_0_0j1 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t1
private theorem n9041_0_0j2 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t2
private theorem n9041_0_0j3 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t3
private theorem n9041_0_0j5 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t5
private theorem n9041_0_0j6 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9041_0_0v (fun _ => activeSpan134) n9041_0_0t6
private theorem n9041_0_0j7 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t7
private theorem n9041_0_0j8 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t8
private theorem n9041_0_0j9 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9041_0_0v (by simp) n9041_0_0t9
private theorem n9041_0_0j4 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9041_valid endpointValue9042_valid endpointPass9041_4
private theorem n9041_0_0j10 : SpanFeatureComponent (atomOwner ⟨9041,by decide⟩) 134 (⟨476960291,707788800,by decide,by decide⟩ : ℚ) (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9041_valid endpointValue9042_valid endpointPass9041_10
theorem atomReplay9041 : Numerics.SpanFeatureBounds (atomOwner ⟨9041,by decide⟩) (atomSpan ⟨9041,by decide⟩) (atomLeft ⟨9041,by decide⟩) (atomRight ⟨9041,by decide⟩) := by
  have hs : atomSpan ⟨9041,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9041,by decide⟩ = (⟨476960291,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9041,by decide⟩ = (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9041_0_0j0
  · exact n9041_0_0j1
  · exact n9041_0_0j2
  · exact n9041_0_0j3
  · exact n9041_0_0j4
  · exact n9041_0_0j5
  · exact n9041_0_0j6
  · exact n9041_0_0j7
  · exact n9041_0_0j8
  · exact n9041_0_0j9
  · exact n9041_0_0j10
private theorem n9042_0_0j0 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t0
private theorem n9042_0_0j1 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t1
private theorem n9042_0_0j2 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t2
private theorem n9042_0_0j3 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t3
private theorem n9042_0_0j5 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t5
private theorem n9042_0_0j6 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9042_0_0v (fun _ => activeSpan134) n9042_0_0t6
private theorem n9042_0_0j7 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t7
private theorem n9042_0_0j8 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t8
private theorem n9042_0_0j9 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9042_0_0v (by simp) n9042_0_0t9
private theorem n9042_0_0j4 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9042_valid endpointValue9043_valid endpointPass9042_4
private theorem n9042_0_0j10 : SpanFeatureComponent (atomOwner ⟨9042,by decide⟩) 134 (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) (⟨141325047,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9042_valid endpointValue9043_valid endpointPass9042_10
theorem atomReplay9042 : Numerics.SpanFeatureBounds (atomOwner ⟨9042,by decide⟩) (atomSpan ⟨9042,by decide⟩) (atomLeft ⟨9042,by decide⟩) (atomRight ⟨9042,by decide⟩) := by
  have hs : atomSpan ⟨9042,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9042,by decide⟩ = (⟨6105166967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9042,by decide⟩ = (⟨141325047,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9042_0_0j0
  · exact n9042_0_0j1
  · exact n9042_0_0j2
  · exact n9042_0_0j3
  · exact n9042_0_0j4
  · exact n9042_0_0j5
  · exact n9042_0_0j6
  · exact n9042_0_0j7
  · exact n9042_0_0j8
  · exact n9042_0_0j9
  · exact n9042_0_0j10
private theorem n9043_0_0j0 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t0
private theorem n9043_0_0j1 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t1
private theorem n9043_0_0j2 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t2
private theorem n9043_0_0j3 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t3
private theorem n9043_0_0j5 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t5
private theorem n9043_0_0j6 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9043_0_0v (fun _ => activeSpan134) n9043_0_0t6
private theorem n9043_0_0j7 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t7
private theorem n9043_0_0j8 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t8
private theorem n9043_0_0j9 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9043_0_0v (by simp) n9043_0_0t9
private theorem n9043_0_0j4 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9043_valid endpointValue9044_valid endpointPass9043_4
private theorem n9043_0_0j10 : SpanFeatureComponent (atomOwner ⟨9043,by decide⟩) 134 (⟨141325047,209715200,by decide,by decide⟩ : ℚ) (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9043_valid endpointValue9044_valid endpointPass9043_10
theorem atomReplay9043 : Numerics.SpanFeatureBounds (atomOwner ⟨9043,by decide⟩) (atomSpan ⟨9043,by decide⟩) (atomLeft ⟨9043,by decide⟩) (atomRight ⟨9043,by decide⟩) := by
  have hs : atomSpan ⟨9043,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9043,by decide⟩ = (⟨141325047,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9043,by decide⟩ = (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9043_0_0j0
  · exact n9043_0_0j1
  · exact n9043_0_0j2
  · exact n9043_0_0j3
  · exact n9043_0_0j4
  · exact n9043_0_0j5
  · exact n9043_0_0j6
  · exact n9043_0_0j7
  · exact n9043_0_0j8
  · exact n9043_0_0j9
  · exact n9043_0_0j10
private theorem n9044_0_0j0 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t0
private theorem n9044_0_0j1 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t1
private theorem n9044_0_0j2 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t2
private theorem n9044_0_0j3 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t3
private theorem n9044_0_0j5 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t5
private theorem n9044_0_0j6 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9044_0_0v (fun _ => activeSpan134) n9044_0_0t6
private theorem n9044_0_0j7 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t7
private theorem n9044_0_0j8 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t8
private theorem n9044_0_0j9 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9044_0_0v (by simp) n9044_0_0t9
private theorem n9044_0_0j4 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9044_valid endpointValue9045_valid endpointPass9044_4
private theorem n9044_0_0j10 : SpanFeatureComponent (atomOwner ⟨9044,by decide⟩) 134 (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) (⟨11924593,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9044_valid endpointValue9045_valid endpointPass9044_10
theorem atomReplay9044 : Numerics.SpanFeatureBounds (atomOwner ⟨9044,by decide⟩) (atomSpan ⟨9044,by decide⟩) (atomLeft ⟨9044,by decide⟩) (atomRight ⟨9044,by decide⟩) := by
  have hs : atomSpan ⟨9044,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9044,by decide⟩ = (⟨30526584569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9044,by decide⟩ = (⟨11924593,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9044_0_0j0
  · exact n9044_0_0j1
  · exact n9044_0_0j2
  · exact n9044_0_0j3
  · exact n9044_0_0j4
  · exact n9044_0_0j5
  · exact n9044_0_0j6
  · exact n9044_0_0j7
  · exact n9044_0_0j8
  · exact n9044_0_0j9
  · exact n9044_0_0j10
private theorem n9045_0_0j0 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t0
private theorem n9045_0_0j1 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t1
private theorem n9045_0_0j2 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t2
private theorem n9045_0_0j3 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t3
private theorem n9045_0_0j5 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t5
private theorem n9045_0_0j6 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9045_0_0v (fun _ => activeSpan134) n9045_0_0t6
private theorem n9045_0_0j7 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t7
private theorem n9045_0_0j8 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t8
private theorem n9045_0_0j9 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9045_0_0v (by simp) n9045_0_0t9
private theorem n9045_0_0j4 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9045_valid endpointValue9046_valid endpointPass9045_4
private theorem n9045_0_0j10 : SpanFeatureComponent (atomOwner ⟨9045,by decide⟩) 134 (⟨11924593,17694720,by decide,by decide⟩ : ℚ) (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9045_valid endpointValue9046_valid endpointPass9045_10
theorem atomReplay9045 : Numerics.SpanFeatureBounds (atomOwner ⟨9045,by decide⟩) (atomSpan ⟨9045,by decide⟩) (atomLeft ⟨9045,by decide⟩) (atomRight ⟨9045,by decide⟩) := by
  have hs : atomSpan ⟨9045,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9045,by decide⟩ = (⟨11924593,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9045,by decide⟩ = (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9045_0_0j0
  · exact n9045_0_0j1
  · exact n9045_0_0j2
  · exact n9045_0_0j3
  · exact n9045_0_0j4
  · exact n9045_0_0j5
  · exact n9045_0_0j6
  · exact n9045_0_0j7
  · exact n9045_0_0j8
  · exact n9045_0_0j9
  · exact n9045_0_0j10
private theorem n9046_0_0j0 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t0
private theorem n9046_0_0j1 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t1
private theorem n9046_0_0j2 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t2
private theorem n9046_0_0j3 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t3
private theorem n9046_0_0j5 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t5
private theorem n9046_0_0j6 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9046_0_0v (fun _ => activeSpan134) n9046_0_0t6
private theorem n9046_0_0j7 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t7
private theorem n9046_0_0j8 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t8
private theorem n9046_0_0j9 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9046_0_0v (by simp) n9046_0_0t9
private theorem n9046_0_0j4 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9046_valid endpointValue9047_valid endpointPass9046_4
private theorem n9046_0_0j10 : SpanFeatureComponent (atomOwner ⟨9046,by decide⟩) 134 (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9046_valid endpointValue9047_valid endpointPass9046_10
theorem atomReplay9046 : Numerics.SpanFeatureBounds (atomOwner ⟨9046,by decide⟩) (atomSpan ⟨9046,by decide⟩) (atomLeft ⟨9046,by decide⟩) (atomRight ⟨9046,by decide⟩) := by
  have hs : atomSpan ⟨9046,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9046,by decide⟩ = (⟨1130641877,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9046,by decide⟩ = (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9046_0_0j0
  · exact n9046_0_0j1
  · exact n9046_0_0j2
  · exact n9046_0_0j3
  · exact n9046_0_0j4
  · exact n9046_0_0j5
  · exact n9046_0_0j6
  · exact n9046_0_0j7
  · exact n9046_0_0j8
  · exact n9046_0_0j9
  · exact n9046_0_0j10
private theorem n9047_0_0j0 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t0
private theorem n9047_0_0j1 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t1
private theorem n9047_0_0j2 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t2
private theorem n9047_0_0j3 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t3
private theorem n9047_0_0j5 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t5
private theorem n9047_0_0j6 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9047_0_0v (fun _ => activeSpan134) n9047_0_0t6
private theorem n9047_0_0j7 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t7
private theorem n9047_0_0j8 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t8
private theorem n9047_0_0j9 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9047_0_0v (by simp) n9047_0_0t9
private theorem n9047_0_0j4 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9047_valid endpointValue9048_valid endpointPass9047_4
private theorem n9047_0_0j10 : SpanFeatureComponent (atomOwner ⟨9047,by decide⟩) 134 (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9047_valid endpointValue9048_valid endpointPass9047_10
theorem atomReplay9047 : Numerics.SpanFeatureBounds (atomOwner ⟨9047,by decide⟩) (atomSpan ⟨9047,by decide⟩) (atomLeft ⟨9047,by decide⟩) (atomRight ⟨9047,by decide⟩) := by
  have hs : atomSpan ⟨9047,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9047,by decide⟩ = (⟨763192559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9047,by decide⟩ = (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9047_0_0j0
  · exact n9047_0_0j1
  · exact n9047_0_0j2
  · exact n9047_0_0j3
  · exact n9047_0_0j4
  · exact n9047_0_0j5
  · exact n9047_0_0j6
  · exact n9047_0_0j7
  · exact n9047_0_0j8
  · exact n9047_0_0j9
  · exact n9047_0_0j10
private theorem n9048_0_0j0 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t0
private theorem n9048_0_0j1 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t1
private theorem n9048_0_0j2 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t2
private theorem n9048_0_0j3 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t3
private theorem n9048_0_0j5 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t5
private theorem n9048_0_0j6 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9048_0_0v (fun _ => activeSpan134) n9048_0_0t6
private theorem n9048_0_0j7 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t7
private theorem n9048_0_0j8 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t8
private theorem n9048_0_0j9 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9048_0_0v (by simp) n9048_0_0t9
private theorem n9048_0_0j4 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9048_valid endpointValue9049_valid endpointPass9048_4
private theorem n9048_0_0j10 : SpanFeatureComponent (atomOwner ⟨9048,by decide⟩) 134 (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) (⟨17666923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9048_valid endpointValue9049_valid endpointPass9048_10
theorem atomReplay9048 : Numerics.SpanFeatureBounds (atomOwner ⟨9048,by decide⟩) (atomSpan ⟨9048,by decide⟩) (atomLeft ⟨9048,by decide⟩) (atomRight ⟨9048,by decide⟩) := by
  have hs : atomSpan ⟨9048,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9048,by decide⟩ = (⟨30528073117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9048,by decide⟩ = (⟨17666923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9048_0_0j0
  · exact n9048_0_0j1
  · exact n9048_0_0j2
  · exact n9048_0_0j3
  · exact n9048_0_0j4
  · exact n9048_0_0j5
  · exact n9048_0_0j6
  · exact n9048_0_0j7
  · exact n9048_0_0j8
  · exact n9048_0_0j9
  · exact n9048_0_0j10
private theorem n9049_0_0j0 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t0
private theorem n9049_0_0j1 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t1
private theorem n9049_0_0j2 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t2
private theorem n9049_0_0j3 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t3
private theorem n9049_0_0j5 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t5
private theorem n9049_0_0j6 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9049_0_0v (fun _ => activeSpan134) n9049_0_0t6
private theorem n9049_0_0j7 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t7
private theorem n9049_0_0j8 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t8
private theorem n9049_0_0j9 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9049_0_0v (by simp) n9049_0_0t9
private theorem n9049_0_0j4 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9049_valid endpointValue9050_valid endpointPass9049_4
private theorem n9049_0_0j10 : SpanFeatureComponent (atomOwner ⟨9049,by decide⟩) 134 (⟨17666923,26214400,by decide,by decide⟩ : ℚ) (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9049_valid endpointValue9050_valid endpointPass9049_10
theorem atomReplay9049 : Numerics.SpanFeatureBounds (atomOwner ⟨9049,by decide⟩) (atomSpan ⟨9049,by decide⟩) (atomLeft ⟨9049,by decide⟩) (atomRight ⟨9049,by decide⟩) := by
  have hs : atomSpan ⟨9049,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9049,by decide⟩ = (⟨17666923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9049,by decide⟩ = (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9049_0_0j0
  · exact n9049_0_0j1
  · exact n9049_0_0j2
  · exact n9049_0_0j3
  · exact n9049_0_0j4
  · exact n9049_0_0j5
  · exact n9049_0_0j6
  · exact n9049_0_0j7
  · exact n9049_0_0j8
  · exact n9049_0_0j9
  · exact n9049_0_0j10
private theorem n9050_0_0j0 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t0
private theorem n9050_0_0j1 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t1
private theorem n9050_0_0j2 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t2
private theorem n9050_0_0j3 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t3
private theorem n9050_0_0j5 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t5
private theorem n9050_0_0j6 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9050_0_0v (fun _ => activeSpan134) n9050_0_0t6
private theorem n9050_0_0j7 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t7
private theorem n9050_0_0j8 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t8
private theorem n9050_0_0j9 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9050_0_0v (by simp) n9050_0_0t9
private theorem n9050_0_0j4 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9050_valid endpointValue9051_valid endpointPass9050_4
private theorem n9050_0_0j10 : SpanFeatureComponent (atomOwner ⟨9050,by decide⟩) 134 (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9050_valid endpointValue9051_valid endpointPass9050_10
theorem atomReplay9050 : Numerics.SpanFeatureBounds (atomOwner ⟨9050,by decide⟩) (atomSpan ⟨9050,by decide⟩) (atomLeft ⟨9050,by decide⟩) (atomRight ⟨9050,by decide⟩) := by
  have hs : atomSpan ⟨9050,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9050,by decide⟩ = (⟨6105762367,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9050,by decide⟩ = (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9050_0_0j0
  · exact n9050_0_0j1
  · exact n9050_0_0j2
  · exact n9050_0_0j3
  · exact n9050_0_0j4
  · exact n9050_0_0j5
  · exact n9050_0_0j6
  · exact n9050_0_0j7
  · exact n9050_0_0j8
  · exact n9050_0_0j9
  · exact n9050_0_0j10
private theorem n9051_0_0j0 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t0
private theorem n9051_0_0j1 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t1
private theorem n9051_0_0j2 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t2
private theorem n9051_0_0j3 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t3
private theorem n9051_0_0j5 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t5
private theorem n9051_0_0j6 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9051_0_0v (fun _ => activeSpan134) n9051_0_0t6
private theorem n9051_0_0j7 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t7
private theorem n9051_0_0j8 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t8
private theorem n9051_0_0j9 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9051_0_0v (by simp) n9051_0_0t9
private theorem n9051_0_0j4 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9051_valid endpointValue9052_valid endpointPass9051_4
private theorem n9051_0_0j10 : SpanFeatureComponent (atomOwner ⟨9051,by decide⟩) 134 (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) (⟨226144791,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9051_valid endpointValue9052_valid endpointPass9051_10
theorem atomReplay9051 : Numerics.SpanFeatureBounds (atomOwner ⟨9051,by decide⟩) (atomSpan ⟨9051,by decide⟩) (atomLeft ⟨9051,by decide⟩) (atomRight ⟨9051,by decide⟩) := by
  have hs : atomSpan ⟨9051,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9051,by decide⟩ = (⟨3816147473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9051,by decide⟩ = (⟨226144791,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9051_0_0j0
  · exact n9051_0_0j1
  · exact n9051_0_0j2
  · exact n9051_0_0j3
  · exact n9051_0_0j4
  · exact n9051_0_0j5
  · exact n9051_0_0j6
  · exact n9051_0_0j7
  · exact n9051_0_0j8
  · exact n9051_0_0j9
  · exact n9051_0_0j10
private theorem n9052_0_0j0 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t0
private theorem n9052_0_0j1 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t1
private theorem n9052_0_0j2 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t2
private theorem n9052_0_0j3 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t3
private theorem n9052_0_0j5 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t5
private theorem n9052_0_0j6 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9052_0_0v (fun _ => activeSpan134) n9052_0_0t6
private theorem n9052_0_0j7 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t7
private theorem n9052_0_0j8 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t8
private theorem n9052_0_0j9 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9052_0_0v (by simp) n9052_0_0t9
private theorem n9052_0_0j4 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9052_valid endpointValue9053_valid endpointPass9052_4
private theorem n9052_0_0j10 : SpanFeatureComponent (atomOwner ⟨9052,by decide⟩) 134 (⟨226144791,335544320,by decide,by decide⟩ : ℚ) (⟨931699,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9052_valid endpointValue9053_valid endpointPass9052_10
theorem atomReplay9052 : Numerics.SpanFeatureBounds (atomOwner ⟨9052,by decide⟩) (atomSpan ⟨9052,by decide⟩) (atomLeft ⟨9052,by decide⟩) (atomRight ⟨9052,by decide⟩) := by
  have hs : atomSpan ⟨9052,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9052,by decide⟩ = (⟨226144791,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9052,by decide⟩ = (⟨931699,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9052_0_0j0
  · exact n9052_0_0j1
  · exact n9052_0_0j2
  · exact n9052_0_0j3
  · exact n9052_0_0j4
  · exact n9052_0_0j5
  · exact n9052_0_0j6
  · exact n9052_0_0j7
  · exact n9052_0_0j8
  · exact n9052_0_0j9
  · exact n9052_0_0j10
private theorem n9053_0_0j0 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t0
private theorem n9053_0_0j1 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t1
private theorem n9053_0_0j2 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t2
private theorem n9053_0_0j3 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t3
private theorem n9053_0_0j5 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t5
private theorem n9053_0_0j6 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9053_0_0v (fun _ => activeSpan134) n9053_0_0t6
private theorem n9053_0_0j7 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t7
private theorem n9053_0_0j8 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t8
private theorem n9053_0_0j9 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9053_0_0v (by simp) n9053_0_0t9
private theorem n9053_0_0j4 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9053_valid endpointValue9054_valid endpointPass9053_4
private theorem n9053_0_0j10 : SpanFeatureComponent (atomOwner ⟨9053,by decide⟩) 134 (⟨931699,1382400,by decide,by decide⟩ : ℚ) (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9053_valid endpointValue9054_valid endpointPass9053_10
theorem atomReplay9053 : Numerics.SpanFeatureBounds (atomOwner ⟨9053,by decide⟩) (atomSpan ⟨9053,by decide⟩) (atomLeft ⟨9053,by decide⟩) (atomRight ⟨9053,by decide⟩) := by
  have hs : atomSpan ⟨9053,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9053,by decide⟩ = (⟨931699,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9053,by decide⟩ = (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9053_0_0j0
  · exact n9053_0_0j1
  · exact n9053_0_0j2
  · exact n9053_0_0j3
  · exact n9053_0_0j4
  · exact n9053_0_0j5
  · exact n9053_0_0j6
  · exact n9053_0_0j7
  · exact n9053_0_0j8
  · exact n9053_0_0j9
  · exact n9053_0_0j10
private theorem n9054_0_0j0 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t0
private theorem n9054_0_0j1 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t1
private theorem n9054_0_0j2 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t2
private theorem n9054_0_0j3 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t3
private theorem n9054_0_0j5 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t5
private theorem n9054_0_0j6 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9054_0_0v (fun _ => activeSpan134) n9054_0_0t6
private theorem n9054_0_0j7 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t7
private theorem n9054_0_0j8 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t8
private theorem n9054_0_0j9 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9054_0_0v (by simp) n9054_0_0t9
private theorem n9054_0_0j4 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9054_valid endpointValue9055_valid endpointPass9054_4
private theorem n9054_0_0j10 : SpanFeatureComponent (atomOwner ⟨9054,by decide⟩) 134 (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) (⟨28269113,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9054_valid endpointValue9055_valid endpointPass9054_10
theorem atomReplay9054 : Numerics.SpanFeatureBounds (atomOwner ⟨9054,by decide⟩) (atomSpan ⟨9054,by decide⟩) (atomLeft ⟨9054,by decide⟩) (atomRight ⟨9054,by decide⟩) := by
  have hs : atomSpan ⟨9054,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9054,by decide⟩ = (⟨30530277919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9054,by decide⟩ = (⟨28269113,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9054_0_0j0
  · exact n9054_0_0j1
  · exact n9054_0_0j2
  · exact n9054_0_0j3
  · exact n9054_0_0j4
  · exact n9054_0_0j5
  · exact n9054_0_0j6
  · exact n9054_0_0j7
  · exact n9054_0_0j8
  · exact n9054_0_0j9
  · exact n9054_0_0j10
private theorem n9055_0_0j0 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t0
private theorem n9055_0_0j1 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t1
private theorem n9055_0_0j2 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t2
private theorem n9055_0_0j3 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t3
private theorem n9055_0_0j5 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t5
private theorem n9055_0_0j6 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9055_0_0v (fun _ => activeSpan134) n9055_0_0t6
private theorem n9055_0_0j7 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t7
private theorem n9055_0_0j8 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t8
private theorem n9055_0_0j9 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9055_0_0v (by simp) n9055_0_0t9
private theorem n9055_0_0j4 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9055_valid endpointValue9056_valid endpointPass9055_4
private theorem n9055_0_0j10 : SpanFeatureComponent (atomOwner ⟨9055,by decide⟩) 134 (⟨28269113,41943040,by decide,by decide⟩ : ℚ) (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9055_valid endpointValue9056_valid endpointPass9055_10
theorem atomReplay9055 : Numerics.SpanFeatureBounds (atomOwner ⟨9055,by decide⟩) (atomSpan ⟨9055,by decide⟩) (atomLeft ⟨9055,by decide⟩) (atomRight ⟨9055,by decide⟩) := by
  have hs : atomSpan ⟨9055,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9055,by decide⟩ = (⟨28269113,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9055,by decide⟩ = (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9055_0_0j0
  · exact n9055_0_0j1
  · exact n9055_0_0j2
  · exact n9055_0_0j3
  · exact n9055_0_0j4
  · exact n9055_0_0j5
  · exact n9055_0_0j6
  · exact n9055_0_0j7
  · exact n9055_0_0j8
  · exact n9055_0_0j9
  · exact n9055_0_0j10

theorem replayPart282 : CoversIndices AtomReplayed 9024 9056 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9024 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9024
  · intro h
    exact atomReplay9025
  · intro h
    exact atomReplay9026
  · intro h
    exact atomReplay9027
  · intro h
    exact atomReplay9028
  · intro h
    exact atomReplay9029
  · intro h
    exact atomReplay9030
  · intro h
    exact atomReplay9031
  · intro h
    exact atomReplay9032
  · intro h
    exact atomReplay9033
  · intro h
    exact atomReplay9034
  · intro h
    exact atomReplay9035
  · intro h
    exact atomReplay9036
  · intro h
    exact atomReplay9037
  · intro h
    exact atomReplay9038
  · intro h
    exact atomReplay9039
  · intro h
    exact atomReplay9040
  · intro h
    exact atomReplay9041
  · intro h
    exact atomReplay9042
  · intro h
    exact atomReplay9043
  · intro h
    exact atomReplay9044
  · intro h
    exact atomReplay9045
  · intro h
    exact atomReplay9046
  · intro h
    exact atomReplay9047
  · intro h
    exact atomReplay9048
  · intro h
    exact atomReplay9049
  · intro h
    exact atomReplay9050
  · intro h
    exact atomReplay9051
  · intro h
    exact atomReplay9052
  · intro h
    exact atomReplay9053
  · intro h
    exact atomReplay9054
  · intro h
    exact atomReplay9055
end Frankl.CertificateFeature
