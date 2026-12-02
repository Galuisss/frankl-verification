import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part104
import Frankl.CertificateFeatureReplay.Part102
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3328_0_0j0 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t0
private theorem n3328_0_0j1 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t1
private theorem n3328_0_0j2 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t2
private theorem n3328_0_0j3 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t3
private theorem n3328_0_0j5 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t5
private theorem n3328_0_0j6 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3328_0_0v (fun _ => activeSpan125) n3328_0_0t6
private theorem n3328_0_0j7 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t7
private theorem n3328_0_0j8 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t8
private theorem n3328_0_0j9 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3328_0_0v (by simp) n3328_0_0t9
private theorem n3328_0_0j4 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3328_valid endpointValue3329_valid endpointPass3328_4
private theorem n3328_0_0j10 : SpanFeatureComponent (atomOwner ⟨3328,by decide⟩) 125 (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3328_valid endpointValue3329_valid endpointPass3328_10
theorem atomReplay3328 : Numerics.SpanFeatureBounds (atomOwner ⟨3328,by decide⟩) (atomSpan ⟨3328,by decide⟩) (atomLeft ⟨3328,by decide⟩) (atomRight ⟨3328,by decide⟩) := by
  have hs : atomSpan ⟨3328,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3328,by decide⟩ = (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3328,by decide⟩ = (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3328_0_0j0
  · exact n3328_0_0j1
  · exact n3328_0_0j2
  · exact n3328_0_0j3
  · exact n3328_0_0j4
  · exact n3328_0_0j5
  · exact n3328_0_0j6
  · exact n3328_0_0j7
  · exact n3328_0_0j8
  · exact n3328_0_0j9
  · exact n3328_0_0j10
private theorem n3329_0_0j0 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t0
private theorem n3329_0_0j1 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t1
private theorem n3329_0_0j2 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t2
private theorem n3329_0_0j3 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t3
private theorem n3329_0_0j5 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t5
private theorem n3329_0_0j6 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3329_0_0v (fun _ => activeSpan125) n3329_0_0t6
private theorem n3329_0_0j7 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t7
private theorem n3329_0_0j8 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t8
private theorem n3329_0_0j9 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3329_0_0v (by simp) n3329_0_0t9
private theorem n3329_0_0j4 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3329_valid endpointValue3330_valid endpointPass3329_4
private theorem n3329_0_0j10 : SpanFeatureComponent (atomOwner ⟨3329,by decide⟩) 125 (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3329_valid endpointValue3330_valid endpointPass3329_10
theorem atomReplay3329 : Numerics.SpanFeatureBounds (atomOwner ⟨3329,by decide⟩) (atomSpan ⟨3329,by decide⟩) (atomLeft ⟨3329,by decide⟩) (atomRight ⟨3329,by decide⟩) := by
  have hs : atomSpan ⟨3329,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3329,by decide⟩ = (⟨710597837,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3329,by decide⟩ = (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3329_0_0j0
  · exact n3329_0_0j1
  · exact n3329_0_0j2
  · exact n3329_0_0j3
  · exact n3329_0_0j4
  · exact n3329_0_0j5
  · exact n3329_0_0j6
  · exact n3329_0_0j7
  · exact n3329_0_0j8
  · exact n3329_0_0j9
  · exact n3329_0_0j10
private theorem n3330_0_0j0 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t0
private theorem n3330_0_0j1 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t1
private theorem n3330_0_0j2 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t2
private theorem n3330_0_0j3 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t3
private theorem n3330_0_0j5 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t5
private theorem n3330_0_0j6 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3330_0_0v (fun _ => activeSpan125) n3330_0_0t6
private theorem n3330_0_0j7 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t7
private theorem n3330_0_0j8 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t8
private theorem n3330_0_0j9 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3330_0_0v (by simp) n3330_0_0t9
private theorem n3330_0_0j4 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3330_valid endpointValue3331_valid endpointPass3330_4
private theorem n3330_0_0j10 : SpanFeatureComponent (atomOwner ⟨3330,by decide⟩) 125 (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) (⟨251,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3330_valid endpointValue3331_valid endpointPass3330_10
theorem atomReplay3330 : Numerics.SpanFeatureBounds (atomOwner ⟨3330,by decide⟩) (atomSpan ⟨3330,by decide⟩) (atomLeft ⟨3330,by decide⟩) (atomRight ⟨3330,by decide⟩) := by
  have hs : atomSpan ⟨3330,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3330,by decide⟩ = (⟨28424355841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3330,by decide⟩ = (⟨251,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3330_0_0j0
  · exact n3330_0_0j1
  · exact n3330_0_0j2
  · exact n3330_0_0j3
  · exact n3330_0_0j4
  · exact n3330_0_0j5
  · exact n3330_0_0j6
  · exact n3330_0_0j7
  · exact n3330_0_0j8
  · exact n3330_0_0j9
  · exact n3330_0_0j10
private theorem n3331_0_0j0 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t0
private theorem n3331_0_0j1 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t1
private theorem n3331_0_0j2 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t2
private theorem n3331_0_0j3 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t3
private theorem n3331_0_0j5 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t5
private theorem n3331_0_0j6 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3331_0_0v (fun _ => activeSpan125) n3331_0_0t6
private theorem n3331_0_0j7 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t7
private theorem n3331_0_0j8 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t8
private theorem n3331_0_0j9 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3331_0_0v (by simp) n3331_0_0t9
private theorem n3331_0_0j4 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3331_valid endpointValue3332_valid endpointPass3331_4
private theorem n3331_0_0j10 : SpanFeatureComponent (atomOwner ⟨3331,by decide⟩) 125 (⟨251,400,by decide,by decide⟩ : ℚ) (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3331_valid endpointValue3332_valid endpointPass3331_10
theorem atomReplay3331 : Numerics.SpanFeatureBounds (atomOwner ⟨3331,by decide⟩) (atomSpan ⟨3331,by decide⟩) (atomLeft ⟨3331,by decide⟩) (atomRight ⟨3331,by decide⟩) := by
  have hs : atomSpan ⟨3331,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3331,by decide⟩ = (⟨251,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3331,by decide⟩ = (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3331_0_0j0
  · exact n3331_0_0j1
  · exact n3331_0_0j2
  · exact n3331_0_0j3
  · exact n3331_0_0j4
  · exact n3331_0_0j5
  · exact n3331_0_0j6
  · exact n3331_0_0j7
  · exact n3331_0_0j8
  · exact n3331_0_0j9
  · exact n3331_0_0j10
private theorem n3332_0_0j0 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t0
private theorem n3332_0_0j1 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t1
private theorem n3332_0_0j2 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t2
private theorem n3332_0_0j3 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t3
private theorem n3332_0_0j5 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t5
private theorem n3332_0_0j6 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3332_0_0v (fun _ => activeSpan125) n3332_0_0t6
private theorem n3332_0_0j7 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t7
private theorem n3332_0_0j8 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t8
private theorem n3332_0_0j9 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3332_0_0v (by simp) n3332_0_0t9
private theorem n3332_0_0j4 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3332_valid endpointValue3333_valid endpointPass3332_4
private theorem n3332_0_0j10 : SpanFeatureComponent (atomOwner ⟨3332,by decide⟩) 125 (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3332_valid endpointValue3333_valid endpointPass3332_10
theorem atomReplay3332 : Numerics.SpanFeatureBounds (atomOwner ⟨3332,by decide⟩) (atomSpan ⟨3332,by decide⟩) (atomLeft ⟨3332,by decide⟩) (atomRight ⟨3332,by decide⟩) := by
  have hs : atomSpan ⟨3332,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3332,by decide⟩ = (⟨1137009623,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3332,by decide⟩ = (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3332_0_0j0
  · exact n3332_0_0j1
  · exact n3332_0_0j2
  · exact n3332_0_0j3
  · exact n3332_0_0j4
  · exact n3332_0_0j5
  · exact n3332_0_0j6
  · exact n3332_0_0j7
  · exact n3332_0_0j8
  · exact n3332_0_0j9
  · exact n3332_0_0j10
private theorem n3333_0_0j0 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t0
private theorem n3333_0_0j1 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t1
private theorem n3333_0_0j2 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t2
private theorem n3333_0_0j3 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t3
private theorem n3333_0_0j5 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t5
private theorem n3333_0_0j6 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3333_0_0v (fun _ => activeSpan125) n3333_0_0t6
private theorem n3333_0_0j7 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t7
private theorem n3333_0_0j8 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t8
private theorem n3333_0_0j9 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3333_0_0v (by simp) n3333_0_0t9
private theorem n3333_0_0j4 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3333_valid endpointValue3334_valid endpointPass3333_4
private theorem n3333_0_0j10 : SpanFeatureComponent (atomOwner ⟨3333,by decide⟩) 125 (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) (⟨210563891,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3333_valid endpointValue3334_valid endpointPass3333_10
theorem atomReplay3333 : Numerics.SpanFeatureBounds (atomOwner ⟨3333,by decide⟩) (atomSpan ⟨3333,by decide⟩) (atomLeft ⟨3333,by decide⟩) (atomRight ⟨3333,by decide⟩) := by
  have hs : atomSpan ⟨3333,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3333,by decide⟩ = (⟨3553210367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3333,by decide⟩ = (⟨210563891,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3333_0_0j0
  · exact n3333_0_0j1
  · exact n3333_0_0j2
  · exact n3333_0_0j3
  · exact n3333_0_0j4
  · exact n3333_0_0j5
  · exact n3333_0_0j6
  · exact n3333_0_0j7
  · exact n3333_0_0j8
  · exact n3333_0_0j9
  · exact n3333_0_0j10
private theorem n3334_0_0j0 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t0
private theorem n3334_0_0j1 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t1
private theorem n3334_0_0j2 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t2
private theorem n3334_0_0j3 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t3
private theorem n3334_0_0j5 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t5
private theorem n3334_0_0j6 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3334_0_0v (fun _ => activeSpan125) n3334_0_0t6
private theorem n3334_0_0j7 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t7
private theorem n3334_0_0j8 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t8
private theorem n3334_0_0j9 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3334_0_0v (by simp) n3334_0_0t9
private theorem n3334_0_0j4 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3334_valid endpointValue3335_valid endpointPass3334_4
private theorem n3334_0_0j10 : SpanFeatureComponent (atomOwner ⟨3334,by decide⟩) 125 (⟨210563891,335544320,by decide,by decide⟩ : ℚ) (⟨444165119,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3334_valid endpointValue3335_valid endpointPass3334_10
theorem atomReplay3334 : Numerics.SpanFeatureBounds (atomOwner ⟨3334,by decide⟩) (atomSpan ⟨3334,by decide⟩) (atomLeft ⟨3334,by decide⟩) (atomRight ⟨3334,by decide⟩) := by
  have hs : atomSpan ⟨3334,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3334,by decide⟩ = (⟨210563891,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3334,by decide⟩ = (⟨444165119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3334_0_0j0
  · exact n3334_0_0j1
  · exact n3334_0_0j2
  · exact n3334_0_0j3
  · exact n3334_0_0j4
  · exact n3334_0_0j5
  · exact n3334_0_0j6
  · exact n3334_0_0j7
  · exact n3334_0_0j8
  · exact n3334_0_0j9
  · exact n3334_0_0j10
private theorem n3335_0_0j0 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t0
private theorem n3335_0_0j1 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t1
private theorem n3335_0_0j2 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t2
private theorem n3335_0_0j3 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t3
private theorem n3335_0_0j5 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t5
private theorem n3335_0_0j6 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3335_0_0v (fun _ => activeSpan125) n3335_0_0t6
private theorem n3335_0_0j7 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t7
private theorem n3335_0_0j8 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t8
private theorem n3335_0_0j9 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3335_0_0v (by simp) n3335_0_0t9
private theorem n3335_0_0j4 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3335_valid endpointValue3336_valid endpointPass3335_4
private theorem n3335_0_0j10 : SpanFeatureComponent (atomOwner ⟨3335,by decide⟩) 125 (⟨444165119,707788800,by decide,by decide⟩ : ℚ) (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3335_valid endpointValue3336_valid endpointPass3335_10
theorem atomReplay3335 : Numerics.SpanFeatureBounds (atomOwner ⟨3335,by decide⟩) (atomSpan ⟨3335,by decide⟩) (atomLeft ⟨3335,by decide⟩) (atomRight ⟨3335,by decide⟩) := by
  have hs : atomSpan ⟨3335,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3335,by decide⟩ = (⟨444165119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3335,by decide⟩ = (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3335_0_0j0
  · exact n3335_0_0j1
  · exact n3335_0_0j2
  · exact n3335_0_0j3
  · exact n3335_0_0j4
  · exact n3335_0_0j5
  · exact n3335_0_0j6
  · exact n3335_0_0j7
  · exact n3335_0_0j8
  · exact n3335_0_0j9
  · exact n3335_0_0j10
private theorem n3336_0_0j0 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t0
private theorem n3336_0_0j1 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t1
private theorem n3336_0_0j2 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t2
private theorem n3336_0_0j3 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t3
private theorem n3336_0_0j5 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t5
private theorem n3336_0_0j6 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3336_0_0v (fun _ => activeSpan125) n3336_0_0t6
private theorem n3336_0_0j7 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t7
private theorem n3336_0_0j8 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t8
private theorem n3336_0_0j9 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3336_0_0v (by simp) n3336_0_0t9
private theorem n3336_0_0j4 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3336_valid endpointValue3337_valid endpointPass3336_4
private theorem n3336_0_0j10 : SpanFeatureComponent (atomOwner ⟨3336,by decide⟩) 125 (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) (⟨5264343,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3336_valid endpointValue3337_valid endpointPass3336_10
theorem atomReplay3336 : Numerics.SpanFeatureBounds (atomOwner ⟨3336,by decide⟩) (atomSpan ⟨3336,by decide⟩) (atomLeft ⟨3336,by decide⟩) (atomRight ⟨3336,by decide⟩) := by
  have hs : atomSpan ⟨3336,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3336,by decide⟩ = (⟨28427009923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3336,by decide⟩ = (⟨5264343,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3336_0_0j0
  · exact n3336_0_0j1
  · exact n3336_0_0j2
  · exact n3336_0_0j3
  · exact n3336_0_0j4
  · exact n3336_0_0j5
  · exact n3336_0_0j6
  · exact n3336_0_0j7
  · exact n3336_0_0j8
  · exact n3336_0_0j9
  · exact n3336_0_0j10
private theorem n3337_0_0j0 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t0
private theorem n3337_0_0j1 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t1
private theorem n3337_0_0j2 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t2
private theorem n3337_0_0j3 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t3
private theorem n3337_0_0j5 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t5
private theorem n3337_0_0j6 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3337_0_0v (fun _ => activeSpan125) n3337_0_0t6
private theorem n3337_0_0j7 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t7
private theorem n3337_0_0j8 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t8
private theorem n3337_0_0j9 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3337_0_0v (by simp) n3337_0_0t9
private theorem n3337_0_0j4 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3337_valid endpointValue3338_valid endpointPass3337_4
private theorem n3337_0_0j10 : SpanFeatureComponent (atomOwner ⟨3337,by decide⟩) 125 (⟨5264343,8388608,by decide,by decide⟩ : ℚ) (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3337_valid endpointValue3338_valid endpointPass3337_10
theorem atomReplay3337 : Numerics.SpanFeatureBounds (atomOwner ⟨3337,by decide⟩) (atomSpan ⟨3337,by decide⟩) (atomLeft ⟨3337,by decide⟩) (atomRight ⟨3337,by decide⟩) := by
  have hs : atomSpan ⟨3337,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3337,by decide⟩ = (⟨5264343,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3337,by decide⟩ = (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3337_0_0j0
  · exact n3337_0_0j1
  · exact n3337_0_0j2
  · exact n3337_0_0j3
  · exact n3337_0_0j4
  · exact n3337_0_0j5
  · exact n3337_0_0j6
  · exact n3337_0_0j7
  · exact n3337_0_0j8
  · exact n3337_0_0j9
  · exact n3337_0_0j10
private theorem n3338_0_0j0 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t0
private theorem n3338_0_0j1 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t1
private theorem n3338_0_0j2 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t2
private theorem n3338_0_0j3 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t3
private theorem n3338_0_0j5 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t5
private theorem n3338_0_0j6 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3338_0_0v (fun _ => activeSpan125) n3338_0_0t6
private theorem n3338_0_0j7 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t7
private theorem n3338_0_0j8 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t8
private theorem n3338_0_0j9 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3338_0_0v (by simp) n3338_0_0t9
private theorem n3338_0_0j4 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3338_valid endpointValue3339_valid endpointPass3338_4
private theorem n3338_0_0j10 : SpanFeatureComponent (atomOwner ⟨3338,by decide⟩) 125 (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) (⟨11104819,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3338_valid endpointValue3339_valid endpointPass3338_10
theorem atomReplay3338 : Numerics.SpanFeatureBounds (atomOwner ⟨3338,by decide⟩) (atomSpan ⟨3338,by decide⟩) (atomLeft ⟨3338,by decide⟩) (atomRight ⟨3338,by decide⟩) := by
  have hs : atomSpan ⟨3338,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3338,by decide⟩ = (⟨28427894441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3338,by decide⟩ = (⟨11104819,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3338_0_0j0
  · exact n3338_0_0j1
  · exact n3338_0_0j2
  · exact n3338_0_0j3
  · exact n3338_0_0j4
  · exact n3338_0_0j5
  · exact n3338_0_0j6
  · exact n3338_0_0j7
  · exact n3338_0_0j8
  · exact n3338_0_0j9
  · exact n3338_0_0j10
private theorem n3339_0_0j0 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t0
private theorem n3339_0_0j1 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t1
private theorem n3339_0_0j2 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t2
private theorem n3339_0_0j3 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t3
private theorem n3339_0_0j5 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t5
private theorem n3339_0_0j6 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3339_0_0v (fun _ => activeSpan125) n3339_0_0t6
private theorem n3339_0_0j7 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t7
private theorem n3339_0_0j8 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t8
private theorem n3339_0_0j9 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3339_0_0v (by simp) n3339_0_0t9
private theorem n3339_0_0j4 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3339_valid endpointValue3340_valid endpointPass3339_4
private theorem n3339_0_0j10 : SpanFeatureComponent (atomOwner ⟨3339,by decide⟩) 125 (⟨11104819,17694720,by decide,by decide⟩ : ℚ) (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3339_valid endpointValue3340_valid endpointPass3339_10
theorem atomReplay3339 : Numerics.SpanFeatureBounds (atomOwner ⟨3339,by decide⟩) (atomSpan ⟨3339,by decide⟩) (atomLeft ⟨3339,by decide⟩) (atomRight ⟨3339,by decide⟩) := by
  have hs : atomSpan ⟨3339,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3339,by decide⟩ = (⟨11104819,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3339,by decide⟩ = (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3339_0_0j0
  · exact n3339_0_0j1
  · exact n3339_0_0j2
  · exact n3339_0_0j3
  · exact n3339_0_0j4
  · exact n3339_0_0j5
  · exact n3339_0_0j6
  · exact n3339_0_0j7
  · exact n3339_0_0j8
  · exact n3339_0_0j9
  · exact n3339_0_0j10
private theorem n3340_0_0j0 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t0
private theorem n3340_0_0j1 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t1
private theorem n3340_0_0j2 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t2
private theorem n3340_0_0j3 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t3
private theorem n3340_0_0j5 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t5
private theorem n3340_0_0j6 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3340_0_0v (fun _ => activeSpan125) n3340_0_0t6
private theorem n3340_0_0j7 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t7
private theorem n3340_0_0j8 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t8
private theorem n3340_0_0j9 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3340_0_0v (by simp) n3340_0_0t9
private theorem n3340_0_0j4 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3340_valid endpointValue3341_valid endpointPass3340_4
private theorem n3340_0_0j10 : SpanFeatureComponent (atomOwner ⟨3340,by decide⟩) 125 (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3340_valid endpointValue3341_valid endpointPass3340_10
theorem atomReplay3340 : Numerics.SpanFeatureBounds (atomOwner ⟨3340,by decide⟩) (atomSpan ⟨3340,by decide⟩) (atomLeft ⟨3340,by decide⟩) (atomRight ⟨3340,by decide⟩) := by
  have hs : atomSpan ⟨3340,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3340,by decide⟩ = (⟨1052917733,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3340,by decide⟩ = (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3340_0_0j0
  · exact n3340_0_0j1
  · exact n3340_0_0j2
  · exact n3340_0_0j3
  · exact n3340_0_0j4
  · exact n3340_0_0j5
  · exact n3340_0_0j6
  · exact n3340_0_0j7
  · exact n3340_0_0j8
  · exact n3340_0_0j9
  · exact n3340_0_0j10
private theorem n3341_0_0j0 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t0
private theorem n3341_0_0j1 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t1
private theorem n3341_0_0j2 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t2
private theorem n3341_0_0j3 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t3
private theorem n3341_0_0j5 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t5
private theorem n3341_0_0j6 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3341_0_0v (fun _ => activeSpan125) n3341_0_0t6
private theorem n3341_0_0j7 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t7
private theorem n3341_0_0j8 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t8
private theorem n3341_0_0j9 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3341_0_0v (by simp) n3341_0_0t9
private theorem n3341_0_0j4 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3341_valid endpointValue3342_valid endpointPass3341_4
private theorem n3341_0_0j10 : SpanFeatureComponent (atomOwner ⟨3341,by decide⟩) 125 (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3341_valid endpointValue3342_valid endpointPass3341_10
theorem atomReplay3341 : Numerics.SpanFeatureBounds (atomOwner ⟨3341,by decide⟩) (atomSpan ⟨3341,by decide⟩) (atomLeft ⟨3341,by decide⟩) (atomRight ⟨3341,by decide⟩) := by
  have hs : atomSpan ⟨3341,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3341,by decide⟩ = (⟨3553652611,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3341,by decide⟩ = (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3341_0_0j0
  · exact n3341_0_0j1
  · exact n3341_0_0j2
  · exact n3341_0_0j3
  · exact n3341_0_0j4
  · exact n3341_0_0j5
  · exact n3341_0_0j6
  · exact n3341_0_0j7
  · exact n3341_0_0j8
  · exact n3341_0_0j9
  · exact n3341_0_0j10
private theorem n3342_0_0j0 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t0
private theorem n3342_0_0j1 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t1
private theorem n3342_0_0j2 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t2
private theorem n3342_0_0j3 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t3
private theorem n3342_0_0j5 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t5
private theorem n3342_0_0j6 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3342_0_0v (fun _ => activeSpan125) n3342_0_0t6
private theorem n3342_0_0j7 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t7
private theorem n3342_0_0j8 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t8
private theorem n3342_0_0j9 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3342_0_0v (by simp) n3342_0_0t9
private theorem n3342_0_0j4 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3342_valid endpointValue3343_valid endpointPass3342_4
private theorem n3342_0_0j10 : SpanFeatureComponent (atomOwner ⟨3342,by decide⟩) 125 (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) (⟨16452607,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3342_valid endpointValue3343_valid endpointPass3342_10
theorem atomReplay3342 : Numerics.SpanFeatureBounds (atomOwner ⟨3342,by decide⟩) (atomSpan ⟨3342,by decide⟩) (atomLeft ⟨3342,by decide⟩) (atomRight ⟨3342,by decide⟩) := by
  have hs : atomSpan ⟨3342,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3342,by decide⟩ = (⟨1137186517,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3342,by decide⟩ = (⟨16452607,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3342_0_0j0
  · exact n3342_0_0j1
  · exact n3342_0_0j2
  · exact n3342_0_0j3
  · exact n3342_0_0j4
  · exact n3342_0_0j5
  · exact n3342_0_0j6
  · exact n3342_0_0j7
  · exact n3342_0_0j8
  · exact n3342_0_0j9
  · exact n3342_0_0j10
private theorem n3343_0_0j0 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t0
private theorem n3343_0_0j1 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t1
private theorem n3343_0_0j2 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t2
private theorem n3343_0_0j3 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t3
private theorem n3343_0_0j5 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t5
private theorem n3343_0_0j6 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3343_0_0v (fun _ => activeSpan125) n3343_0_0t6
private theorem n3343_0_0j7 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t7
private theorem n3343_0_0j8 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t8
private theorem n3343_0_0j9 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3343_0_0v (by simp) n3343_0_0t9
private theorem n3343_0_0j4 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3343_valid endpointValue3344_valid endpointPass3343_4
private theorem n3343_0_0j10 : SpanFeatureComponent (atomOwner ⟨3343,by decide⟩) 125 (⟨16452607,26214400,by decide,by decide⟩ : ℚ) (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3343_valid endpointValue3344_valid endpointPass3343_10
theorem atomReplay3343 : Numerics.SpanFeatureBounds (atomOwner ⟨3343,by decide⟩) (atomSpan ⟨3343,by decide⟩) (atomLeft ⟨3343,by decide⟩) (atomRight ⟨3343,by decide⟩) := by
  have hs : atomSpan ⟨3343,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3343,by decide⟩ = (⟨16452607,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3343,by decide⟩ = (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3343_0_0j0
  · exact n3343_0_0j1
  · exact n3343_0_0j2
  · exact n3343_0_0j3
  · exact n3343_0_0j4
  · exact n3343_0_0j5
  · exact n3343_0_0j6
  · exact n3343_0_0j7
  · exact n3343_0_0j8
  · exact n3343_0_0j9
  · exact n3343_0_0j10
private theorem n3344_0_0j0 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t0
private theorem n3344_0_0j1 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t1
private theorem n3344_0_0j2 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t2
private theorem n3344_0_0j3 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t3
private theorem n3344_0_0j5 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t5
private theorem n3344_0_0j6 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3344_0_0v (fun _ => activeSpan125) n3344_0_0t6
private theorem n3344_0_0j7 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t7
private theorem n3344_0_0j8 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t8
private theorem n3344_0_0j9 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3344_0_0v (by simp) n3344_0_0t9
private theorem n3344_0_0j4 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3344_valid endpointValue3345_valid endpointPass3344_4
private theorem n3344_0_0j10 : SpanFeatureComponent (atomOwner ⟨3344,by decide⟩) 125 (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3344_valid endpointValue3345_valid endpointPass3344_10
theorem atomReplay3344 : Numerics.SpanFeatureBounds (atomOwner ⟨3344,by decide⟩) (atomSpan ⟨3344,by decide⟩) (atomLeft ⟨3344,by decide⟩) (atomRight ⟨3344,by decide⟩) := by
  have hs : atomSpan ⟨3344,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3344,by decide⟩ = (⟨5686109359,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3344,by decide⟩ = (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3344_0_0j0
  · exact n3344_0_0j1
  · exact n3344_0_0j2
  · exact n3344_0_0j3
  · exact n3344_0_0j4
  · exact n3344_0_0j5
  · exact n3344_0_0j6
  · exact n3344_0_0j7
  · exact n3344_0_0j8
  · exact n3344_0_0j9
  · exact n3344_0_0j10
private theorem n3345_0_0j0 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t0
private theorem n3345_0_0j1 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t1
private theorem n3345_0_0j2 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t2
private theorem n3345_0_0j3 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t3
private theorem n3345_0_0j5 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t5
private theorem n3345_0_0j6 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3345_0_0v (fun _ => activeSpan125) n3345_0_0t6
private theorem n3345_0_0j7 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t7
private theorem n3345_0_0j8 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t8
private theorem n3345_0_0j9 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3345_0_0v (by simp) n3345_0_0t9
private theorem n3345_0_0j4 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3345_valid endpointValue3346_valid endpointPass3345_4
private theorem n3345_0_0j10 : SpanFeatureComponent (atomOwner ⟨3345,by decide⟩) 125 (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3345_valid endpointValue3346_valid endpointPass3345_10
theorem atomReplay3345 : Numerics.SpanFeatureBounds (atomOwner ⟨3345,by decide⟩) (atomSpan ⟨3345,by decide⟩) (atomLeft ⟨3345,by decide⟩) (atomRight ⟨3345,by decide⟩) := by
  have hs : atomSpan ⟨3345,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3345,by decide⟩ = (⟨3553873577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3345,by decide⟩ = (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3345_0_0j0
  · exact n3345_0_0j1
  · exact n3345_0_0j2
  · exact n3345_0_0j3
  · exact n3345_0_0j4
  · exact n3345_0_0j5
  · exact n3345_0_0j6
  · exact n3345_0_0j7
  · exact n3345_0_0j8
  · exact n3345_0_0j9
  · exact n3345_0_0j10
private theorem n3346_0_0j0 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t0
private theorem n3346_0_0j1 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t1
private theorem n3346_0_0j2 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t2
private theorem n3346_0_0j3 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t3
private theorem n3346_0_0j5 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t5
private theorem n3346_0_0j6 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3346_0_0v (fun _ => activeSpan125) n3346_0_0t6
private theorem n3346_0_0j7 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t7
private theorem n3346_0_0j8 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t8
private theorem n3346_0_0j9 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3346_0_0v (by simp) n3346_0_0t9
private theorem n3346_0_0j4 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3346_valid endpointValue3347_valid endpointPass3346_4
private theorem n3346_0_0j10 : SpanFeatureComponent (atomOwner ⟨3346,by decide⟩) 125 (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) (⟨277655,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3346_valid endpointValue3347_valid endpointPass3346_10
theorem atomReplay3346 : Numerics.SpanFeatureBounds (atomOwner ⟨3346,by decide⟩) (atomSpan ⟨3346,by decide⟩) (atomLeft ⟨3346,by decide⟩) (atomRight ⟨3346,by decide⟩) := by
  have hs : atomSpan ⟨3346,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3346,by decide⟩ = (⟨1053015939,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3346,by decide⟩ = (⟨277655,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3346_0_0j0
  · exact n3346_0_0j1
  · exact n3346_0_0j2
  · exact n3346_0_0j3
  · exact n3346_0_0j4
  · exact n3346_0_0j5
  · exact n3346_0_0j6
  · exact n3346_0_0j7
  · exact n3346_0_0j8
  · exact n3346_0_0j9
  · exact n3346_0_0j10
private theorem n3347_0_0j0 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t0
private theorem n3347_0_0j1 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t1
private theorem n3347_0_0j2 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t2
private theorem n3347_0_0j3 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t3
private theorem n3347_0_0j5 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t5
private theorem n3347_0_0j6 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3347_0_0v (fun _ => activeSpan125) n3347_0_0t6
private theorem n3347_0_0j7 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t7
private theorem n3347_0_0j8 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t8
private theorem n3347_0_0j9 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3347_0_0v (by simp) n3347_0_0t9
private theorem n3347_0_0j4 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3347_valid endpointValue3348_valid endpointPass3347_4
private theorem n3347_0_0j10 : SpanFeatureComponent (atomOwner ⟨3347,by decide⟩) 125 (⟨277655,442368,by decide,by decide⟩ : ℚ) (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3347_valid endpointValue3348_valid endpointPass3347_10
theorem atomReplay3347 : Numerics.SpanFeatureBounds (atomOwner ⟨3347,by decide⟩) (atomSpan ⟨3347,by decide⟩) (atomLeft ⟨3347,by decide⟩) (atomRight ⟨3347,by decide⟩) := by
  have hs : atomSpan ⟨3347,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3347,by decide⟩ = (⟨277655,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3347,by decide⟩ = (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3347_0_0j0
  · exact n3347_0_0j1
  · exact n3347_0_0j2
  · exact n3347_0_0j3
  · exact n3347_0_0j4
  · exact n3347_0_0j5
  · exact n3347_0_0j6
  · exact n3347_0_0j7
  · exact n3347_0_0j8
  · exact n3347_0_0j9
  · exact n3347_0_0j10
private theorem n3348_0_0j0 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t0
private theorem n3348_0_0j1 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t1
private theorem n3348_0_0j2 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t2
private theorem n3348_0_0j3 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t3
private theorem n3348_0_0j5 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t5
private theorem n3348_0_0j6 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3348_0_0v (fun _ => activeSpan125) n3348_0_0t6
private theorem n3348_0_0j7 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t7
private theorem n3348_0_0j8 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t8
private theorem n3348_0_0j9 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3348_0_0v (by simp) n3348_0_0t9
private theorem n3348_0_0j4 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3348_valid endpointValue3349_valid endpointPass3348_4
private theorem n3348_0_0j10 : SpanFeatureComponent (atomOwner ⟨3348,by decide⟩) 125 (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) (⟨5265325,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3348_valid endpointValue3349_valid endpointPass3348_10
theorem atomReplay3348 : Numerics.SpanFeatureBounds (atomOwner ⟨3348,by decide⟩) (atomSpan ⟨3348,by decide⟩) (atomLeft ⟨3348,by decide⟩) (atomRight ⟨3348,by decide⟩) := by
  have hs : atomSpan ⟨3348,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3348,by decide⟩ = (⟨28432313551,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3348,by decide⟩ = (⟨5265325,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3348_0_0j0
  · exact n3348_0_0j1
  · exact n3348_0_0j2
  · exact n3348_0_0j3
  · exact n3348_0_0j4
  · exact n3348_0_0j5
  · exact n3348_0_0j6
  · exact n3348_0_0j7
  · exact n3348_0_0j8
  · exact n3348_0_0j9
  · exact n3348_0_0j10
private theorem n3349_0_0j0 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t0
private theorem n3349_0_0j1 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t1
private theorem n3349_0_0j2 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t2
private theorem n3349_0_0j3 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t3
private theorem n3349_0_0j5 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t5
private theorem n3349_0_0j6 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3349_0_0v (fun _ => activeSpan125) n3349_0_0t6
private theorem n3349_0_0j7 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t7
private theorem n3349_0_0j8 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t8
private theorem n3349_0_0j9 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3349_0_0v (by simp) n3349_0_0t9
private theorem n3349_0_0j4 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3349_valid endpointValue3350_valid endpointPass3349_4
private theorem n3349_0_0j10 : SpanFeatureComponent (atomOwner ⟨3349,by decide⟩) 125 (⟨5265325,8388608,by decide,by decide⟩ : ℚ) (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3349_valid endpointValue3350_valid endpointPass3349_10
theorem atomReplay3349 : Numerics.SpanFeatureBounds (atomOwner ⟨3349,by decide⟩) (atomSpan ⟨3349,by decide⟩) (atomLeft ⟨3349,by decide⟩) (atomRight ⟨3349,by decide⟩) := by
  have hs : atomSpan ⟨3349,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3349,by decide⟩ = (⟨5265325,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3349,by decide⟩ = (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3349_0_0j0
  · exact n3349_0_0j1
  · exact n3349_0_0j2
  · exact n3349_0_0j3
  · exact n3349_0_0j4
  · exact n3349_0_0j5
  · exact n3349_0_0j6
  · exact n3349_0_0j7
  · exact n3349_0_0j8
  · exact n3349_0_0j9
  · exact n3349_0_0j10
private theorem n3350_0_0j0 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t0
private theorem n3350_0_0j1 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t1
private theorem n3350_0_0j2 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t2
private theorem n3350_0_0j3 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t3
private theorem n3350_0_0j5 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t5
private theorem n3350_0_0j6 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3350_0_0v (fun _ => activeSpan125) n3350_0_0t6
private theorem n3350_0_0j7 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t7
private theorem n3350_0_0j8 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t8
private theorem n3350_0_0j9 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3350_0_0v (by simp) n3350_0_0t9
private theorem n3350_0_0j4 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3350_valid endpointValue3351_valid endpointPass3350_4
private theorem n3350_0_0j10 : SpanFeatureComponent (atomOwner ⟨3350,by decide⟩) 125 (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) (⟨444275587,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3350_valid endpointValue3351_valid endpointPass3350_10
theorem atomReplay3350 : Numerics.SpanFeatureBounds (atomOwner ⟨3350,by decide⟩) (atomSpan ⟨3350,by decide⟩) (atomLeft ⟨3350,by decide⟩) (atomRight ⟨3350,by decide⟩) := by
  have hs : atomSpan ⟨3350,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3350,by decide⟩ = (⟨28433196341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3350,by decide⟩ = (⟨444275587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3350_0_0j0
  · exact n3350_0_0j1
  · exact n3350_0_0j2
  · exact n3350_0_0j3
  · exact n3350_0_0j4
  · exact n3350_0_0j5
  · exact n3350_0_0j6
  · exact n3350_0_0j7
  · exact n3350_0_0j8
  · exact n3350_0_0j9
  · exact n3350_0_0j10
private theorem n3351_0_0j0 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t0
private theorem n3351_0_0j1 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t1
private theorem n3351_0_0j2 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t2
private theorem n3351_0_0j3 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t3
private theorem n3351_0_0j5 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t5
private theorem n3351_0_0j6 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3351_0_0v (fun _ => activeSpan125) n3351_0_0t6
private theorem n3351_0_0j7 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t7
private theorem n3351_0_0j8 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t8
private theorem n3351_0_0j9 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3351_0_0v (by simp) n3351_0_0t9
private theorem n3351_0_0j4 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3351_valid endpointValue3352_valid endpointPass3351_4
private theorem n3351_0_0j10 : SpanFeatureComponent (atomOwner ⟨3351,by decide⟩) 125 (⟨444275587,707788800,by decide,by decide⟩ : ℚ) (⟨42124561,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3351_valid endpointValue3352_valid endpointPass3351_10
theorem atomReplay3351 : Numerics.SpanFeatureBounds (atomOwner ⟨3351,by decide⟩) (atomSpan ⟨3351,by decide⟩) (atomLeft ⟨3351,by decide⟩) (atomRight ⟨3351,by decide⟩) := by
  have hs : atomSpan ⟨3351,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3351,by decide⟩ = (⟨444275587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3351,by decide⟩ = (⟨42124561,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3351_0_0j0
  · exact n3351_0_0j1
  · exact n3351_0_0j2
  · exact n3351_0_0j3
  · exact n3351_0_0j4
  · exact n3351_0_0j5
  · exact n3351_0_0j6
  · exact n3351_0_0j7
  · exact n3351_0_0j8
  · exact n3351_0_0j9
  · exact n3351_0_0j10
private theorem n3352_0_0j0 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t0
private theorem n3352_0_0j1 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t1
private theorem n3352_0_0j2 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t2
private theorem n3352_0_0j3 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t3
private theorem n3352_0_0j5 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t5
private theorem n3352_0_0j6 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3352_0_0v (fun _ => activeSpan125) n3352_0_0t6
private theorem n3352_0_0j7 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t7
private theorem n3352_0_0j8 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t8
private theorem n3352_0_0j9 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3352_0_0v (by simp) n3352_0_0t9
private theorem n3352_0_0j4 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3352_valid endpointValue3353_valid endpointPass3352_4
private theorem n3352_0_0j10 : SpanFeatureComponent (atomOwner ⟨3352,by decide⟩) 125 (⟨42124561,67108864,by decide,by decide⟩ : ℚ) (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3352_valid endpointValue3353_valid endpointPass3352_10
theorem atomReplay3352 : Numerics.SpanFeatureBounds (atomOwner ⟨3352,by decide⟩) (atomSpan ⟨3352,by decide⟩) (atomLeft ⟨3352,by decide⟩) (atomRight ⟨3352,by decide⟩) := by
  have hs : atomSpan ⟨3352,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3352,by decide⟩ = (⟨42124561,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3352,by decide⟩ = (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3352_0_0j0
  · exact n3352_0_0j1
  · exact n3352_0_0j2
  · exact n3352_0_0j3
  · exact n3352_0_0j4
  · exact n3352_0_0j5
  · exact n3352_0_0j6
  · exact n3352_0_0j7
  · exact n3352_0_0j8
  · exact n3352_0_0j9
  · exact n3352_0_0j10
private theorem n3353_0_0j0 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t0
private theorem n3353_0_0j1 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t1
private theorem n3353_0_0j2 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t2
private theorem n3353_0_0j3 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t3
private theorem n3353_0_0j5 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t5
private theorem n3353_0_0j6 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3353_0_0v (fun _ => activeSpan125) n3353_0_0t6
private theorem n3353_0_0j7 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t7
private theorem n3353_0_0j8 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t8
private theorem n3353_0_0j9 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3353_0_0v (by simp) n3353_0_0t9
private theorem n3353_0_0j4 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3353_valid endpointValue3354_valid endpointPass3353_4
private theorem n3353_0_0j10 : SpanFeatureComponent (atomOwner ⟨3353,by decide⟩) 125 (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3353_valid endpointValue3354_valid endpointPass3353_10
theorem atomReplay3353 : Numerics.SpanFeatureBounds (atomOwner ⟨3353,by decide⟩) (atomSpan ⟨3353,by decide⟩) (atomLeft ⟨3353,by decide⟩) (atomRight ⟨3353,by decide⟩) := by
  have hs : atomSpan ⟨3353,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3353,by decide⟩ = (⟨3554314957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3353,by decide⟩ = (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3353_0_0j0
  · exact n3353_0_0j1
  · exact n3353_0_0j2
  · exact n3353_0_0j3
  · exact n3353_0_0j4
  · exact n3353_0_0j5
  · exact n3353_0_0j6
  · exact n3353_0_0j7
  · exact n3353_0_0j8
  · exact n3353_0_0j9
  · exact n3353_0_0j10
private theorem n3354_0_0j0 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t0
private theorem n3354_0_0j1 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t1
private theorem n3354_0_0j2 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t2
private theorem n3354_0_0j3 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t3
private theorem n3354_0_0j5 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t5
private theorem n3354_0_0j6 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3354_0_0v (fun _ => activeSpan125) n3354_0_0t6
private theorem n3354_0_0j7 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t7
private theorem n3354_0_0j8 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t8
private theorem n3354_0_0j9 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3354_0_0v (by simp) n3354_0_0t9
private theorem n3354_0_0j4 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3354_valid endpointValue3355_valid endpointPass3354_4
private theorem n3354_0_0j10 : SpanFeatureComponent (atomOwner ⟨3354,by decide⟩) 125 (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) (⟨2056959,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3354_valid endpointValue3355_valid endpointPass3354_10
theorem atomReplay3354 : Numerics.SpanFeatureBounds (atomOwner ⟨3354,by decide⟩) (atomSpan ⟨3354,by decide⟩) (atomLeft ⟨3354,by decide⟩) (atomRight ⟨3354,by decide⟩) := by
  have hs : atomSpan ⟨3354,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3354,by decide⟩ = (⟨5686992101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3354,by decide⟩ = (⟨2056959,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3354_0_0j0
  · exact n3354_0_0j1
  · exact n3354_0_0j2
  · exact n3354_0_0j3
  · exact n3354_0_0j4
  · exact n3354_0_0j5
  · exact n3354_0_0j6
  · exact n3354_0_0j7
  · exact n3354_0_0j8
  · exact n3354_0_0j9
  · exact n3354_0_0j10
private theorem n3355_0_0j0 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t0
private theorem n3355_0_0j1 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t1
private theorem n3355_0_0j2 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t2
private theorem n3355_0_0j3 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t3
private theorem n3355_0_0j5 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t5
private theorem n3355_0_0j6 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3355_0_0v (fun _ => activeSpan125) n3355_0_0t6
private theorem n3355_0_0j7 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t7
private theorem n3355_0_0j8 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t8
private theorem n3355_0_0j9 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3355_0_0v (by simp) n3355_0_0t9
private theorem n3355_0_0j4 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3355_valid endpointValue3356_valid endpointPass3355_4
private theorem n3355_0_0j10 : SpanFeatureComponent (atomOwner ⟨3355,by decide⟩) 125 (⟨2056959,3276800,by decide,by decide⟩ : ℚ) (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3355_valid endpointValue3356_valid endpointPass3355_10
theorem atomReplay3355 : Numerics.SpanFeatureBounds (atomOwner ⟨3355,by decide⟩) (atomSpan ⟨3355,by decide⟩) (atomLeft ⟨3355,by decide⟩) (atomRight ⟨3355,by decide⟩) := by
  have hs : atomSpan ⟨3355,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3355,by decide⟩ = (⟨2056959,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3355,by decide⟩ = (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3355_0_0j0
  · exact n3355_0_0j1
  · exact n3355_0_0j2
  · exact n3355_0_0j3
  · exact n3355_0_0j4
  · exact n3355_0_0j5
  · exact n3355_0_0j6
  · exact n3355_0_0j7
  · exact n3355_0_0j8
  · exact n3355_0_0j9
  · exact n3355_0_0j10
private theorem n3356_0_0j0 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t0
private theorem n3356_0_0j1 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t1
private theorem n3356_0_0j2 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t2
private theorem n3356_0_0j3 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t3
private theorem n3356_0_0j5 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t5
private theorem n3356_0_0j6 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3356_0_0v (fun _ => activeSpan125) n3356_0_0t6
private theorem n3356_0_0j7 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t7
private theorem n3356_0_0j8 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t8
private theorem n3356_0_0j9 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3356_0_0v (by simp) n3356_0_0t9
private theorem n3356_0_0j4 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3356_valid endpointValue3357_valid endpointPass3356_4
private theorem n3356_0_0j10 : SpanFeatureComponent (atomOwner ⟨3356,by decide⟩) 125 (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) (⟨142181411,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3356_valid endpointValue3357_valid endpointPass3356_10
theorem atomReplay3356 : Numerics.SpanFeatureBounds (atomOwner ⟨3356,by decide⟩) (atomSpan ⟨3356,by decide⟩) (atomLeft ⟨3356,by decide⟩) (atomRight ⟨3356,by decide⟩) := by
  have hs : atomSpan ⟨3356,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3356,by decide⟩ = (⟨28435841783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3356,by decide⟩ = (⟨142181411,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3356_0_0j0
  · exact n3356_0_0j1
  · exact n3356_0_0j2
  · exact n3356_0_0j3
  · exact n3356_0_0j4
  · exact n3356_0_0j5
  · exact n3356_0_0j6
  · exact n3356_0_0j7
  · exact n3356_0_0j8
  · exact n3356_0_0j9
  · exact n3356_0_0j10
private theorem n3357_0_0j0 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t0
private theorem n3357_0_0j1 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t1
private theorem n3357_0_0j2 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t2
private theorem n3357_0_0j3 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t3
private theorem n3357_0_0j5 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t5
private theorem n3357_0_0j6 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3357_0_0v (fun _ => activeSpan125) n3357_0_0t6
private theorem n3357_0_0j7 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t7
private theorem n3357_0_0j8 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t8
private theorem n3357_0_0j9 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3357_0_0v (by simp) n3357_0_0t9
private theorem n3357_0_0j4 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3357_valid endpointValue3358_valid endpointPass3357_4
private theorem n3357_0_0j10 : SpanFeatureComponent (atomOwner ⟨3357,by decide⟩) 125 (⟨142181411,226492416,by decide,by decide⟩ : ℚ) (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3357_valid endpointValue3358_valid endpointPass3357_10
theorem atomReplay3357 : Numerics.SpanFeatureBounds (atomOwner ⟨3357,by decide⟩) (atomSpan ⟨3357,by decide⟩) (atomLeft ⟨3357,by decide⟩) (atomRight ⟨3357,by decide⟩) := by
  have hs : atomSpan ⟨3357,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3357,by decide⟩ = (⟨142181411,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3357,by decide⟩ = (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3357_0_0j0
  · exact n3357_0_0j1
  · exact n3357_0_0j2
  · exact n3357_0_0j3
  · exact n3357_0_0j4
  · exact n3357_0_0j5
  · exact n3357_0_0j6
  · exact n3357_0_0j7
  · exact n3357_0_0j8
  · exact n3357_0_0j9
  · exact n3357_0_0j10
private theorem n3358_0_0j0 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t0
private theorem n3358_0_0j1 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t1
private theorem n3358_0_0j2 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t2
private theorem n3358_0_0j3 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t3
private theorem n3358_0_0j5 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t5
private theorem n3358_0_0j6 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3358_0_0v (fun _ => activeSpan125) n3358_0_0t6
private theorem n3358_0_0j7 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t7
private theorem n3358_0_0j8 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t8
private theorem n3358_0_0j9 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3358_0_0v (by simp) n3358_0_0t9
private theorem n3358_0_0j4 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3358_valid endpointValue3359_valid endpointPass3358_4
private theorem n3358_0_0j10 : SpanFeatureComponent (atomOwner ⟨3358,by decide⟩) 125 (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) (⟨88866133,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3358_valid endpointValue3359_valid endpointPass3358_10
theorem atomReplay3358 : Numerics.SpanFeatureBounds (atomOwner ⟨3358,by decide⟩) (atomSpan ⟨3358,by decide⟩) (atomLeft ⟨3358,by decide⟩) (atomRight ⟨3358,by decide⟩) := by
  have hs : atomSpan ⟨3358,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3358,by decide⟩ = (⟨1053211943,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3358,by decide⟩ = (⟨88866133,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3358_0_0j0
  · exact n3358_0_0j1
  · exact n3358_0_0j2
  · exact n3358_0_0j3
  · exact n3358_0_0j4
  · exact n3358_0_0j5
  · exact n3358_0_0j6
  · exact n3358_0_0j7
  · exact n3358_0_0j8
  · exact n3358_0_0j9
  · exact n3358_0_0j10
private theorem n3359_0_0j0 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t0
private theorem n3359_0_0j1 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t1
private theorem n3359_0_0j2 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t2
private theorem n3359_0_0j3 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t3
private theorem n3359_0_0j5 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t5
private theorem n3359_0_0j6 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3359_0_0v (fun _ => activeSpan125) n3359_0_0t6
private theorem n3359_0_0j7 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t7
private theorem n3359_0_0j8 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t8
private theorem n3359_0_0j9 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3359_0_0v (by simp) n3359_0_0t9
private theorem n3359_0_0j4 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3359_valid endpointValue3360_valid endpointPass3359_4
private theorem n3359_0_0j10 : SpanFeatureComponent (atomOwner ⟨3359,by decide⟩) 125 (⟨88866133,141557760,by decide,by decide⟩ : ℚ) (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3359_valid endpointValue3360_valid endpointPass3359_10
theorem atomReplay3359 : Numerics.SpanFeatureBounds (atomOwner ⟨3359,by decide⟩) (atomSpan ⟨3359,by decide⟩) (atomLeft ⟨3359,by decide⟩) (atomRight ⟨3359,by decide⟩) := by
  have hs : atomSpan ⟨3359,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3359,by decide⟩ = (⟨88866133,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3359,by decide⟩ = (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3359_0_0j0
  · exact n3359_0_0j1
  · exact n3359_0_0j2
  · exact n3359_0_0j3
  · exact n3359_0_0j4
  · exact n3359_0_0j5
  · exact n3359_0_0j6
  · exact n3359_0_0j7
  · exact n3359_0_0j8
  · exact n3359_0_0j9
  · exact n3359_0_0j10

theorem replayPart104 : CoversIndices AtomReplayed 3328 3360 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3328 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3328
  · intro h
    exact atomReplay3329
  · intro h
    exact atomReplay3330
  · intro h
    exact atomReplay3331
  · intro h
    exact atomReplay3332
  · intro h
    exact atomReplay3333
  · intro h
    exact atomReplay3334
  · intro h
    exact atomReplay3335
  · intro h
    exact atomReplay3336
  · intro h
    exact atomReplay3337
  · intro h
    exact atomReplay3338
  · intro h
    exact atomReplay3339
  · intro h
    exact atomReplay3340
  · intro h
    exact atomReplay3341
  · intro h
    exact atomReplay3342
  · intro h
    exact atomReplay3343
  · intro h
    exact atomReplay3344
  · intro h
    exact atomReplay3345
  · intro h
    exact atomReplay3346
  · intro h
    exact atomReplay3347
  · intro h
    exact atomReplay3348
  · intro h
    exact atomReplay3349
  · intro h
    exact atomReplay3350
  · intro h
    exact atomReplay3351
  · intro h
    exact atomReplay3352
  · intro h
    exact atomReplay3353
  · intro h
    exact atomReplay3354
  · intro h
    exact atomReplay3355
  · intro h
    exact atomReplay3356
  · intro h
    exact atomReplay3357
  · intro h
    exact atomReplay3358
  · intro h
    exact atomReplay3359
end Frankl.CertificateFeature
