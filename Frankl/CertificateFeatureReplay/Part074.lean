import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part074
import Frankl.CertificateFeatureReplay.Part072
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2368_0_0j0 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t0
private theorem n2368_0_0j1 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t1
private theorem n2368_0_0j2 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t2
private theorem n2368_0_0j3 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t3
private theorem n2368_0_0j5 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t5
private theorem n2368_0_0j6 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2368_0_0v (fun _ => activeSpan123) n2368_0_0t6
private theorem n2368_0_0j7 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t7
private theorem n2368_0_0j8 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t8
private theorem n2368_0_0j9 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2368_0_0v (by simp) n2368_0_0t9
private theorem n2368_0_0j4 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2368_valid endpointValue2369_valid endpointPass2368_4
private theorem n2368_0_0j10 : SpanFeatureComponent (atomOwner ⟨2368,by decide⟩) 123 (⟨16225131,26214400,by decide,by decide⟩ : ℚ) (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2368_valid endpointValue2369_valid endpointPass2368_10
theorem atomReplay2368 : Numerics.SpanFeatureBounds (atomOwner ⟨2368,by decide⟩) (atomSpan ⟨2368,by decide⟩) (atomLeft ⟨2368,by decide⟩) (atomRight ⟨2368,by decide⟩) := by
  have hs : atomSpan ⟨2368,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2368,by decide⟩ = (⟨16225131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2368,by decide⟩ = (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2368_0_0j0
  · exact n2368_0_0j1
  · exact n2368_0_0j2
  · exact n2368_0_0j3
  · exact n2368_0_0j4
  · exact n2368_0_0j5
  · exact n2368_0_0j6
  · exact n2368_0_0j7
  · exact n2368_0_0j8
  · exact n2368_0_0j9
  · exact n2368_0_0j10
private theorem n2369_0_0j0 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t0
private theorem n2369_0_0j1 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t1
private theorem n2369_0_0j2 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t2
private theorem n2369_0_0j3 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t3
private theorem n2369_0_0j5 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t5
private theorem n2369_0_0j6 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2369_0_0v (fun _ => activeSpan123) n2369_0_0t6
private theorem n2369_0_0j7 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t7
private theorem n2369_0_0j8 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t8
private theorem n2369_0_0j9 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2369_0_0v (by simp) n2369_0_0t9
private theorem n2369_0_0j4 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2369_valid endpointValue2370_valid endpointPass2369_4
private theorem n2369_0_0j10 : SpanFeatureComponent (atomOwner ⟨2369,by decide⟩) 123 (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2369_valid endpointValue2370_valid endpointPass2369_10
theorem atomReplay2369 : Numerics.SpanFeatureBounds (atomOwner ⟨2369,by decide⟩) (atomSpan ⟨2369,by decide⟩) (atomLeft ⟨2369,by decide⟩) (atomRight ⟨2369,by decide⟩) := by
  have hs : atomSpan ⟨2369,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2369,by decide⟩ = (⟨28037395259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2369,by decide⟩ = (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2369_0_0j0
  · exact n2369_0_0j1
  · exact n2369_0_0j2
  · exact n2369_0_0j3
  · exact n2369_0_0j4
  · exact n2369_0_0j5
  · exact n2369_0_0j6
  · exact n2369_0_0j7
  · exact n2369_0_0j8
  · exact n2369_0_0j9
  · exact n2369_0_0j10
private theorem n2370_0_0j0 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t0
private theorem n2370_0_0j1 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t1
private theorem n2370_0_0j2 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t2
private theorem n2370_0_0j3 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t3
private theorem n2370_0_0j5 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t5
private theorem n2370_0_0j6 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2370_0_0v (fun _ => activeSpan123) n2370_0_0t6
private theorem n2370_0_0j7 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t7
private theorem n2370_0_0j8 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t8
private theorem n2370_0_0j9 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2370_0_0v (by simp) n2370_0_0t9
private theorem n2370_0_0j4 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2370_valid endpointValue2371_valid endpointPass2370_4
private theorem n2370_0_0j10 : SpanFeatureComponent (atomOwner ⟨2370,by decide⟩) 123 (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2370_valid endpointValue2371_valid endpointPass2370_10
theorem atomReplay2370 : Numerics.SpanFeatureBounds (atomOwner ⟨2370,by decide⟩) (atomSpan ⟨2370,by decide⟩) (atomLeft ⟨2370,by decide⟩) (atomRight ⟨2370,by decide⟩) := by
  have hs : atomSpan ⟨2370,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2370,by decide⟩ = (⟨3504720401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2370,by decide⟩ = (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2370_0_0j0
  · exact n2370_0_0j1
  · exact n2370_0_0j2
  · exact n2370_0_0j3
  · exact n2370_0_0j4
  · exact n2370_0_0j5
  · exact n2370_0_0j6
  · exact n2370_0_0j7
  · exact n2370_0_0j8
  · exact n2370_0_0j9
  · exact n2370_0_0j10
private theorem n2371_0_0j0 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t0
private theorem n2371_0_0j1 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t1
private theorem n2371_0_0j2 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t2
private theorem n2371_0_0j3 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t3
private theorem n2371_0_0j5 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t5
private theorem n2371_0_0j6 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2371_0_0v (fun _ => activeSpan123) n2371_0_0t6
private theorem n2371_0_0j7 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t7
private theorem n2371_0_0j8 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t8
private theorem n2371_0_0j9 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2371_0_0v (by simp) n2371_0_0t9
private theorem n2371_0_0j4 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2371_valid endpointValue2372_valid endpointPass2371_4
private theorem n2371_0_0j10 : SpanFeatureComponent (atomOwner ⟨2371,by decide⟩) 123 (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) (⟨855667,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2371_valid endpointValue2372_valid endpointPass2371_10
theorem atomReplay2371 : Numerics.SpanFeatureBounds (atomOwner ⟨2371,by decide⟩) (atomSpan ⟨2371,by decide⟩) (atomLeft ⟨2371,by decide⟩) (atomRight ⟨2371,by decide⟩) := by
  have hs : atomSpan ⟨2371,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2371,by decide⟩ = (⟨1038449267,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2371,by decide⟩ = (⟨855667,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2371_0_0j0
  · exact n2371_0_0j1
  · exact n2371_0_0j2
  · exact n2371_0_0j3
  · exact n2371_0_0j4
  · exact n2371_0_0j5
  · exact n2371_0_0j6
  · exact n2371_0_0j7
  · exact n2371_0_0j8
  · exact n2371_0_0j9
  · exact n2371_0_0j10
private theorem n2372_0_0j0 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t0
private theorem n2372_0_0j1 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t1
private theorem n2372_0_0j2 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t2
private theorem n2372_0_0j3 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t3
private theorem n2372_0_0j5 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t5
private theorem n2372_0_0j6 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2372_0_0v (fun _ => activeSpan123) n2372_0_0t6
private theorem n2372_0_0j7 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t7
private theorem n2372_0_0j8 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t8
private theorem n2372_0_0j9 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2372_0_0v (by simp) n2372_0_0t9
private theorem n2372_0_0j4 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2372_valid endpointValue2373_valid endpointPass2372_4
private theorem n2372_0_0j10 : SpanFeatureComponent (atomOwner ⟨2372,by decide⟩) 123 (⟨855667,1382400,by decide,by decide⟩ : ℚ) (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2372_valid endpointValue2373_valid endpointPass2372_10
theorem atomReplay2372 : Numerics.SpanFeatureBounds (atomOwner ⟨2372,by decide⟩) (atomSpan ⟨2372,by decide⟩) (atomLeft ⟨2372,by decide⟩) (atomRight ⟨2372,by decide⟩) := by
  have hs : atomSpan ⟨2372,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2372,by decide⟩ = (⟨855667,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2372,by decide⟩ = (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2372_0_0j0
  · exact n2372_0_0j1
  · exact n2372_0_0j2
  · exact n2372_0_0j3
  · exact n2372_0_0j4
  · exact n2372_0_0j5
  · exact n2372_0_0j6
  · exact n2372_0_0j7
  · exact n2372_0_0j8
  · exact n2372_0_0j9
  · exact n2372_0_0j10
private theorem n2373_0_0j0 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t0
private theorem n2373_0_0j1 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t1
private theorem n2373_0_0j2 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t2
private theorem n2373_0_0j3 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t3
private theorem n2373_0_0j5 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t5
private theorem n2373_0_0j6 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2373_0_0v (fun _ => activeSpan123) n2373_0_0t6
private theorem n2373_0_0j7 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t7
private theorem n2373_0_0j8 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t8
private theorem n2373_0_0j9 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2373_0_0v (by simp) n2373_0_0t9
private theorem n2373_0_0j4 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2373_valid endpointValue2374_valid endpointPass2373_4
private theorem n2373_0_0j10 : SpanFeatureComponent (atomOwner ⟨2373,by decide⟩) 123 (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) (⟨129811229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2373_valid endpointValue2374_valid endpointPass2373_10
theorem atomReplay2373 : Numerics.SpanFeatureBounds (atomOwner ⟨2373,by decide⟩) (atomSpan ⟨2373,by decide⟩) (atomLeft ⟨2373,by decide⟩) (atomRight ⟨2373,by decide⟩) := by
  have hs : atomSpan ⟨2373,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2373,by decide⟩ = (⟨28038861343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2373,by decide⟩ = (⟨129811229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2373_0_0j0
  · exact n2373_0_0j1
  · exact n2373_0_0j2
  · exact n2373_0_0j3
  · exact n2373_0_0j4
  · exact n2373_0_0j5
  · exact n2373_0_0j6
  · exact n2373_0_0j7
  · exact n2373_0_0j8
  · exact n2373_0_0j9
  · exact n2373_0_0j10
private theorem n2374_0_0j0 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t0
private theorem n2374_0_0j1 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t1
private theorem n2374_0_0j2 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t2
private theorem n2374_0_0j3 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t3
private theorem n2374_0_0j5 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t5
private theorem n2374_0_0j6 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2374_0_0v (fun _ => activeSpan123) n2374_0_0t6
private theorem n2374_0_0j7 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t7
private theorem n2374_0_0j8 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t8
private theorem n2374_0_0j9 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2374_0_0v (by simp) n2374_0_0t9
private theorem n2374_0_0j4 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2374_valid endpointValue2375_valid endpointPass2374_4
private theorem n2374_0_0j10 : SpanFeatureComponent (atomOwner ⟨2374,by decide⟩) 123 (⟨129811229,209715200,by decide,by decide⟩ : ℚ) (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2374_valid endpointValue2375_valid endpointPass2374_10
theorem atomReplay2374 : Numerics.SpanFeatureBounds (atomOwner ⟨2374,by decide⟩) (atomSpan ⟨2374,by decide⟩) (atomLeft ⟨2374,by decide⟩) (atomRight ⟨2374,by decide⟩) := by
  have hs : atomSpan ⟨2374,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2374,by decide⟩ = (⟨129811229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2374,by decide⟩ = (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2374_0_0j0
  · exact n2374_0_0j1
  · exact n2374_0_0j2
  · exact n2374_0_0j3
  · exact n2374_0_0j4
  · exact n2374_0_0j5
  · exact n2374_0_0j6
  · exact n2374_0_0j7
  · exact n2374_0_0j8
  · exact n2374_0_0j9
  · exact n2374_0_0j10
private theorem n2375_0_0j0 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t0
private theorem n2375_0_0j1 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t1
private theorem n2375_0_0j2 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t2
private theorem n2375_0_0j3 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t3
private theorem n2375_0_0j5 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t5
private theorem n2375_0_0j6 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2375_0_0v (fun _ => activeSpan123) n2375_0_0t6
private theorem n2375_0_0j7 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t7
private theorem n2375_0_0j8 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t8
private theorem n2375_0_0j9 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2375_0_0v (by simp) n2375_0_0t9
private theorem n2375_0_0j4 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2375_valid endpointValue2376_valid endpointPass2375_4
private theorem n2375_0_0j10 : SpanFeatureComponent (atomOwner ⟨2375,by decide⟩) 123 (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) (⟨438124231,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2375_valid endpointValue2376_valid endpointPass2375_10
theorem atomReplay2375 : Numerics.SpanFeatureBounds (atomOwner ⟨2375,by decide⟩) (atomSpan ⟨2375,by decide⟩) (atomLeft ⟨2375,by decide⟩) (atomRight ⟨2375,by decide⟩) := by
  have hs : atomSpan ⟨2375,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2375,by decide⟩ = (⟨28039588613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2375,by decide⟩ = (⟨438124231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2375_0_0j0
  · exact n2375_0_0j1
  · exact n2375_0_0j2
  · exact n2375_0_0j3
  · exact n2375_0_0j4
  · exact n2375_0_0j5
  · exact n2375_0_0j6
  · exact n2375_0_0j7
  · exact n2375_0_0j8
  · exact n2375_0_0j9
  · exact n2375_0_0j10
private theorem n2376_0_0j0 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t0
private theorem n2376_0_0j1 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t1
private theorem n2376_0_0j2 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t2
private theorem n2376_0_0j3 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t3
private theorem n2376_0_0j5 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t5
private theorem n2376_0_0j6 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2376_0_0v (fun _ => activeSpan123) n2376_0_0t6
private theorem n2376_0_0j7 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t7
private theorem n2376_0_0j8 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t8
private theorem n2376_0_0j9 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2376_0_0v (by simp) n2376_0_0t9
private theorem n2376_0_0j4 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2376_valid endpointValue2377_valid endpointPass2376_4
private theorem n2376_0_0j10 : SpanFeatureComponent (atomOwner ⟨2376,by decide⟩) 123 (⟨438124231,707788800,by decide,by decide⟩ : ℚ) (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2376_valid endpointValue2377_valid endpointPass2376_10
theorem atomReplay2376 : Numerics.SpanFeatureBounds (atomOwner ⟨2376,by decide⟩) (atomSpan ⟨2376,by decide⟩) (atomLeft ⟨2376,by decide⟩) (atomRight ⟨2376,by decide⟩) := by
  have hs : atomSpan ⟨2376,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2376,by decide⟩ = (⟨438124231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2376,by decide⟩ = (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2376_0_0j0
  · exact n2376_0_0j1
  · exact n2376_0_0j2
  · exact n2376_0_0j3
  · exact n2376_0_0j4
  · exact n2376_0_0j5
  · exact n2376_0_0j6
  · exact n2376_0_0j7
  · exact n2376_0_0j8
  · exact n2376_0_0j9
  · exact n2376_0_0j10
private theorem n2377_0_0j0 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t0
private theorem n2377_0_0j1 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t1
private theorem n2377_0_0j2 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t2
private theorem n2377_0_0j3 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t3
private theorem n2377_0_0j5 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t5
private theorem n2377_0_0j6 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2377_0_0v (fun _ => activeSpan123) n2377_0_0t6
private theorem n2377_0_0j7 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t7
private theorem n2377_0_0j8 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t8
private theorem n2377_0_0j9 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2377_0_0v (by simp) n2377_0_0t9
private theorem n2377_0_0j4 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2377_valid endpointValue2378_valid endpointPass2377_4
private theorem n2377_0_0j10 : SpanFeatureComponent (atomOwner ⟨2377,by decide⟩) 123 (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) (⟨2028457,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2377_valid endpointValue2378_valid endpointPass2377_10
theorem atomReplay2377 : Numerics.SpanFeatureBounds (atomOwner ⟨2377,by decide⟩) (atomSpan ⟨2377,by decide⟩) (atomLeft ⟨2377,by decide⟩) (atomRight ⟨2377,by decide⟩) := by
  have hs : atomSpan ⟨2377,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2377,by decide⟩ = (⟨3505084021,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2377,by decide⟩ = (⟨2028457,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2377_0_0j0
  · exact n2377_0_0j1
  · exact n2377_0_0j2
  · exact n2377_0_0j3
  · exact n2377_0_0j4
  · exact n2377_0_0j5
  · exact n2377_0_0j6
  · exact n2377_0_0j7
  · exact n2377_0_0j8
  · exact n2377_0_0j9
  · exact n2377_0_0j10
private theorem n2378_0_0j0 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t0
private theorem n2378_0_0j1 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t1
private theorem n2378_0_0j2 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t2
private theorem n2378_0_0j3 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t3
private theorem n2378_0_0j5 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t5
private theorem n2378_0_0j6 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2378_0_0v (fun _ => activeSpan123) n2378_0_0t6
private theorem n2378_0_0j7 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t7
private theorem n2378_0_0j8 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t8
private theorem n2378_0_0j9 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2378_0_0v (by simp) n2378_0_0t9
private theorem n2378_0_0j4 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2378_valid endpointValue2379_valid endpointPass2378_4
private theorem n2378_0_0j10 : SpanFeatureComponent (atomOwner ⟨2378,by decide⟩) 123 (⟨2028457,3276800,by decide,by decide⟩ : ℚ) (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2378_valid endpointValue2379_valid endpointPass2378_10
theorem atomReplay2378 : Numerics.SpanFeatureBounds (atomOwner ⟨2378,by decide⟩) (atomSpan ⟨2378,by decide⟩) (atomLeft ⟨2378,by decide⟩) (atomRight ⟨2378,by decide⟩) := by
  have hs : atomSpan ⟨2378,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2378,by decide⟩ = (⟨2028457,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2378,by decide⟩ = (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2378_0_0j0
  · exact n2378_0_0j1
  · exact n2378_0_0j2
  · exact n2378_0_0j3
  · exact n2378_0_0j4
  · exact n2378_0_0j5
  · exact n2378_0_0j6
  · exact n2378_0_0j7
  · exact n2378_0_0j8
  · exact n2378_0_0j9
  · exact n2378_0_0j10
private theorem n2379_0_0j0 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t0
private theorem n2379_0_0j1 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t1
private theorem n2379_0_0j2 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t2
private theorem n2379_0_0j3 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t3
private theorem n2379_0_0j5 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t5
private theorem n2379_0_0j6 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2379_0_0v (fun _ => activeSpan123) n2379_0_0t6
private theorem n2379_0_0j7 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t7
private theorem n2379_0_0j8 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t8
private theorem n2379_0_0j9 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2379_0_0v (by simp) n2379_0_0t9
private theorem n2379_0_0j4 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2379_valid endpointValue2380_valid endpointPass2379_4
private theorem n2379_0_0j10 : SpanFeatureComponent (atomOwner ⟨2379,by decide⟩) 123 (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) (⟨438168941,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2379_valid endpointValue2380_valid endpointPass2379_10
theorem atomReplay2379 : Numerics.SpanFeatureBounds (atomOwner ⟨2379,by decide⟩) (atomSpan ⟨2379,by decide⟩) (atomLeft ⟨2379,by decide⟩) (atomRight ⟨2379,by decide⟩) := by
  have hs : atomSpan ⟨2379,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2379,by decide⟩ = (⟨3505262867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2379,by decide⟩ = (⟨438168941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2379_0_0j0
  · exact n2379_0_0j1
  · exact n2379_0_0j2
  · exact n2379_0_0j3
  · exact n2379_0_0j4
  · exact n2379_0_0j5
  · exact n2379_0_0j6
  · exact n2379_0_0j7
  · exact n2379_0_0j8
  · exact n2379_0_0j9
  · exact n2379_0_0j10
private theorem n2380_0_0j0 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t0
private theorem n2380_0_0j1 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t1
private theorem n2380_0_0j2 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t2
private theorem n2380_0_0j3 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t3
private theorem n2380_0_0j5 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t5
private theorem n2380_0_0j6 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2380_0_0v (fun _ => activeSpan123) n2380_0_0t6
private theorem n2380_0_0j7 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t7
private theorem n2380_0_0j8 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t8
private theorem n2380_0_0j9 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2380_0_0v (by simp) n2380_0_0t9
private theorem n2380_0_0j4 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2380_valid endpointValue2381_valid endpointPass2380_4
private theorem n2380_0_0j10 : SpanFeatureComponent (atomOwner ⟨2380,by decide⟩) 123 (⟨438168941,707788800,by decide,by decide⟩ : ℚ) (⟨129831099,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2380_valid endpointValue2381_valid endpointPass2380_10
theorem atomReplay2380 : Numerics.SpanFeatureBounds (atomOwner ⟨2380,by decide⟩) (atomSpan ⟨2380,by decide⟩) (atomLeft ⟨2380,by decide⟩) (atomRight ⟨2380,by decide⟩) := by
  have hs : atomSpan ⟨2380,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2380,by decide⟩ = (⟨438168941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2380,by decide⟩ = (⟨129831099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2380_0_0j0
  · exact n2380_0_0j1
  · exact n2380_0_0j2
  · exact n2380_0_0j3
  · exact n2380_0_0j4
  · exact n2380_0_0j5
  · exact n2380_0_0j6
  · exact n2380_0_0j7
  · exact n2380_0_0j8
  · exact n2380_0_0j9
  · exact n2380_0_0j10
private theorem n2381_0_0j0 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t0
private theorem n2381_0_0j1 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t1
private theorem n2381_0_0j2 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t2
private theorem n2381_0_0j3 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t3
private theorem n2381_0_0j5 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t5
private theorem n2381_0_0j6 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2381_0_0v (fun _ => activeSpan123) n2381_0_0t6
private theorem n2381_0_0j7 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t7
private theorem n2381_0_0j8 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t8
private theorem n2381_0_0j9 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2381_0_0v (by simp) n2381_0_0t9
private theorem n2381_0_0j4 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2381_valid endpointValue2382_valid endpointPass2381_4
private theorem n2381_0_0j10 : SpanFeatureComponent (atomOwner ⟨2381,by decide⟩) 123 (⟨129831099,209715200,by decide,by decide⟩ : ℚ) (⟨6846733,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2381_valid endpointValue2382_valid endpointPass2381_10
theorem atomReplay2381 : Numerics.SpanFeatureBounds (atomOwner ⟨2381,by decide⟩) (atomSpan ⟨2381,by decide⟩) (atomLeft ⟨2381,by decide⟩) (atomRight ⟨2381,by decide⟩) := by
  have hs : atomSpan ⟨2381,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2381,by decide⟩ = (⟨129831099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2381,by decide⟩ = (⟨6846733,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2381_0_0j0
  · exact n2381_0_0j1
  · exact n2381_0_0j2
  · exact n2381_0_0j3
  · exact n2381_0_0j4
  · exact n2381_0_0j5
  · exact n2381_0_0j6
  · exact n2381_0_0j7
  · exact n2381_0_0j8
  · exact n2381_0_0j9
  · exact n2381_0_0j10
private theorem n2382_0_0j0 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t0
private theorem n2382_0_0j1 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t1
private theorem n2382_0_0j2 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t2
private theorem n2382_0_0j3 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t3
private theorem n2382_0_0j5 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t5
private theorem n2382_0_0j6 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2382_0_0v (fun _ => activeSpan123) n2382_0_0t6
private theorem n2382_0_0j7 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t7
private theorem n2382_0_0j8 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t8
private theorem n2382_0_0j9 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2382_0_0v (by simp) n2382_0_0t9
private theorem n2382_0_0j4 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2382_valid endpointValue2383_valid endpointPass2382_4
private theorem n2382_0_0j10 : SpanFeatureComponent (atomOwner ⟨2382,by decide⟩) 123 (⟨6846733,11059200,by decide,by decide⟩ : ℚ) (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2382_valid endpointValue2383_valid endpointPass2382_10
theorem atomReplay2382 : Numerics.SpanFeatureBounds (atomOwner ⟨2382,by decide⟩) (atomSpan ⟨2382,by decide⟩) (atomLeft ⟨2382,by decide⟩) (atomRight ⟨2382,by decide⟩) := by
  have hs : atomSpan ⟨2382,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2382,by decide⟩ = (⟨6846733,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2382,by decide⟩ = (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2382_0_0j0
  · exact n2382_0_0j1
  · exact n2382_0_0j2
  · exact n2382_0_0j3
  · exact n2382_0_0j4
  · exact n2382_0_0j5
  · exact n2382_0_0j6
  · exact n2382_0_0j7
  · exact n2382_0_0j8
  · exact n2382_0_0j9
  · exact n2382_0_0j10
private theorem n2383_0_0j0 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t0
private theorem n2383_0_0j1 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t1
private theorem n2383_0_0j2 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t2
private theorem n2383_0_0j3 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t3
private theorem n2383_0_0j5 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t5
private theorem n2383_0_0j6 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2383_0_0v (fun _ => activeSpan123) n2383_0_0t6
private theorem n2383_0_0j7 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t7
private theorem n2383_0_0j8 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t8
private theorem n2383_0_0j9 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2383_0_0v (by simp) n2383_0_0t9
private theorem n2383_0_0j4 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2383_valid endpointValue2384_valid endpointPass2383_4
private theorem n2383_0_0j10 : SpanFeatureComponent (atomOwner ⟨2383,by decide⟩) 123 (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) (⟨16230097,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2383_valid endpointValue2384_valid endpointPass2383_10
theorem atomReplay2383 : Numerics.SpanFeatureBounds (atomOwner ⟨2383,by decide⟩) (atomSpan ⟨2383,by decide⟩) (atomLeft ⟨2383,by decide⟩) (atomRight ⟨2383,by decide⟩) := by
  have hs : atomSpan ⟨2383,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2383,by decide⟩ = (⟨3505614391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2383,by decide⟩ = (⟨16230097,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2383_0_0j0
  · exact n2383_0_0j1
  · exact n2383_0_0j2
  · exact n2383_0_0j3
  · exact n2383_0_0j4
  · exact n2383_0_0j5
  · exact n2383_0_0j6
  · exact n2383_0_0j7
  · exact n2383_0_0j8
  · exact n2383_0_0j9
  · exact n2383_0_0j10
private theorem n2384_0_0j0 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t0
private theorem n2384_0_0j1 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t1
private theorem n2384_0_0j2 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t2
private theorem n2384_0_0j3 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t3
private theorem n2384_0_0j5 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t5
private theorem n2384_0_0j6 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2384_0_0v (fun _ => activeSpan123) n2384_0_0t6
private theorem n2384_0_0j7 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t7
private theorem n2384_0_0j8 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t8
private theorem n2384_0_0j9 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2384_0_0v (by simp) n2384_0_0t9
private theorem n2384_0_0j4 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2384_valid endpointValue2385_valid endpointPass2384_4
private theorem n2384_0_0j10 : SpanFeatureComponent (atomOwner ⟨2384,by decide⟩) 123 (⟨16230097,26214400,by decide,by decide⟩ : ℚ) (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2384_valid endpointValue2385_valid endpointPass2384_10
theorem atomReplay2384 : Numerics.SpanFeatureBounds (atomOwner ⟨2384,by decide⟩) (atomSpan ⟨2384,by decide⟩) (atomLeft ⟨2384,by decide⟩) (atomRight ⟨2384,by decide⟩) := by
  have hs : atomSpan ⟨2384,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2384,by decide⟩ = (⟨16230097,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2384,by decide⟩ = (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2384_0_0j0
  · exact n2384_0_0j1
  · exact n2384_0_0j2
  · exact n2384_0_0j3
  · exact n2384_0_0j4
  · exact n2384_0_0j5
  · exact n2384_0_0j6
  · exact n2384_0_0j7
  · exact n2384_0_0j8
  · exact n2384_0_0j9
  · exact n2384_0_0j10
private theorem n2385_0_0j0 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t0
private theorem n2385_0_0j1 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t1
private theorem n2385_0_0j2 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t2
private theorem n2385_0_0j3 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t3
private theorem n2385_0_0j5 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t5
private theorem n2385_0_0j6 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2385_0_0v (fun _ => activeSpan123) n2385_0_0t6
private theorem n2385_0_0j7 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t7
private theorem n2385_0_0j8 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t8
private theorem n2385_0_0j9 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2385_0_0v (by simp) n2385_0_0t9
private theorem n2385_0_0j4 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2385_valid endpointValue2386_valid endpointPass2385_4
private theorem n2385_0_0j10 : SpanFeatureComponent (atomOwner ⟨2385,by decide⟩) 123 (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) (⟨54779257,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2385_valid endpointValue2386_valid endpointPass2385_10
theorem atomReplay2385 : Numerics.SpanFeatureBounds (atomOwner ⟨2385,by decide⟩) (atomSpan ⟨2385,by decide⟩) (atomLeft ⟨2385,by decide⟩) (atomRight ⟨2385,by decide⟩) := by
  have hs : atomSpan ⟨2385,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2385,by decide⟩ = (⟨3505786973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2385,by decide⟩ = (⟨54779257,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2385_0_0j0
  · exact n2385_0_0j1
  · exact n2385_0_0j2
  · exact n2385_0_0j3
  · exact n2385_0_0j4
  · exact n2385_0_0j5
  · exact n2385_0_0j6
  · exact n2385_0_0j7
  · exact n2385_0_0j8
  · exact n2385_0_0j9
  · exact n2385_0_0j10
private theorem n2386_0_0j0 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t0
private theorem n2386_0_0j1 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t1
private theorem n2386_0_0j2 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t2
private theorem n2386_0_0j3 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t3
private theorem n2386_0_0j5 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t5
private theorem n2386_0_0j6 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2386_0_0v (fun _ => activeSpan123) n2386_0_0t6
private theorem n2386_0_0j7 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t7
private theorem n2386_0_0j8 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t8
private theorem n2386_0_0j9 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2386_0_0v (by simp) n2386_0_0t9
private theorem n2386_0_0j4 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2386_valid endpointValue2387_valid endpointPass2386_4
private theorem n2386_0_0j10 : SpanFeatureComponent (atomOwner ⟨2386,by decide⟩) 123 (⟨54779257,88473600,by decide,by decide⟩ : ℚ) (⟨129850273,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2386_valid endpointValue2387_valid endpointPass2386_10
theorem atomReplay2386 : Numerics.SpanFeatureBounds (atomOwner ⟨2386,by decide⟩) (atomSpan ⟨2386,by decide⟩) (atomLeft ⟨2386,by decide⟩) (atomRight ⟨2386,by decide⟩) := by
  have hs : atomSpan ⟨2386,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2386,by decide⟩ = (⟨54779257,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2386,by decide⟩ = (⟨129850273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2386_0_0j0
  · exact n2386_0_0j1
  · exact n2386_0_0j2
  · exact n2386_0_0j3
  · exact n2386_0_0j4
  · exact n2386_0_0j5
  · exact n2386_0_0j6
  · exact n2386_0_0j7
  · exact n2386_0_0j8
  · exact n2386_0_0j9
  · exact n2386_0_0j10
private theorem n2387_0_0j0 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t0
private theorem n2387_0_0j1 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t1
private theorem n2387_0_0j2 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t2
private theorem n2387_0_0j3 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t3
private theorem n2387_0_0j5 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t5
private theorem n2387_0_0j6 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2387_0_0v (fun _ => activeSpan123) n2387_0_0t6
private theorem n2387_0_0j7 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t7
private theorem n2387_0_0j8 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t8
private theorem n2387_0_0j9 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2387_0_0v (by simp) n2387_0_0t9
private theorem n2387_0_0j4 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2387_valid endpointValue2388_valid endpointPass2387_4
private theorem n2387_0_0j10 : SpanFeatureComponent (atomOwner ⟨2387,by decide⟩) 123 (⟨129850273,209715200,by decide,by decide⟩ : ℚ) (⟨438255217,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2387_valid endpointValue2388_valid endpointPass2387_10
theorem atomReplay2387 : Numerics.SpanFeatureBounds (atomOwner ⟨2387,by decide⟩) (atomSpan ⟨2387,by decide⟩) (atomLeft ⟨2387,by decide⟩) (atomRight ⟨2387,by decide⟩) := by
  have hs : atomSpan ⟨2387,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2387,by decide⟩ = (⟨129850273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2387,by decide⟩ = (⟨438255217,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2387_0_0j0
  · exact n2387_0_0j1
  · exact n2387_0_0j2
  · exact n2387_0_0j3
  · exact n2387_0_0j4
  · exact n2387_0_0j5
  · exact n2387_0_0j6
  · exact n2387_0_0j7
  · exact n2387_0_0j8
  · exact n2387_0_0j9
  · exact n2387_0_0j10
private theorem n2388_0_0j0 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t0
private theorem n2388_0_0j1 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t1
private theorem n2388_0_0j2 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t2
private theorem n2388_0_0j3 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t3
private theorem n2388_0_0j5 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t5
private theorem n2388_0_0j6 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2388_0_0v (fun _ => activeSpan123) n2388_0_0t6
private theorem n2388_0_0j7 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t7
private theorem n2388_0_0j8 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t8
private theorem n2388_0_0j9 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2388_0_0v (by simp) n2388_0_0t9
private theorem n2388_0_0j4 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2388_valid endpointValue2389_valid endpointPass2388_4
private theorem n2388_0_0j10 : SpanFeatureComponent (atomOwner ⟨2388,by decide⟩) 123 (⟨438255217,707788800,by decide,by decide⟩ : ℚ) (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2388_valid endpointValue2389_valid endpointPass2388_10
theorem atomReplay2388 : Numerics.SpanFeatureBounds (atomOwner ⟨2388,by decide⟩) (atomSpan ⟨2388,by decide⟩) (atomLeft ⟨2388,by decide⟩) (atomRight ⟨2388,by decide⟩) := by
  have hs : atomSpan ⟨2388,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2388,by decide⟩ = (⟨438255217,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2388,by decide⟩ = (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2388_0_0j0
  · exact n2388_0_0j1
  · exact n2388_0_0j2
  · exact n2388_0_0j3
  · exact n2388_0_0j4
  · exact n2388_0_0j5
  · exact n2388_0_0j6
  · exact n2388_0_0j7
  · exact n2388_0_0j8
  · exact n2388_0_0j9
  · exact n2388_0_0j10
private theorem n2389_0_0j0 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t0
private theorem n2389_0_0j1 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t1
private theorem n2389_0_0j2 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t2
private theorem n2389_0_0j3 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t3
private theorem n2389_0_0j5 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t5
private theorem n2389_0_0j6 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2389_0_0v (fun _ => activeSpan123) n2389_0_0t6
private theorem n2389_0_0j7 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t7
private theorem n2389_0_0j8 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t8
private theorem n2389_0_0j9 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2389_0_0v (by simp) n2389_0_0t9
private theorem n2389_0_0j4 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2389_valid endpointValue2390_valid endpointPass2389_4
private theorem n2389_0_0j10 : SpanFeatureComponent (atomOwner ⟨2389,by decide⟩) 123 (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) (⟨3963,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2389_valid endpointValue2390_valid endpointPass2389_10
theorem atomReplay2389 : Numerics.SpanFeatureBounds (atomOwner ⟨2389,by decide⟩) (atomSpan ⟨2389,by decide⟩) (atomLeft ⟨2389,by decide⟩) (atomRight ⟨2389,by decide⟩) := by
  have hs : atomSpan ⟨2389,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2389,by decide⟩ = (⟨3506125537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2389,by decide⟩ = (⟨3963,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2389_0_0j0
  · exact n2389_0_0j1
  · exact n2389_0_0j2
  · exact n2389_0_0j3
  · exact n2389_0_0j4
  · exact n2389_0_0j5
  · exact n2389_0_0j6
  · exact n2389_0_0j7
  · exact n2389_0_0j8
  · exact n2389_0_0j9
  · exact n2389_0_0j10
private theorem n2390_0_0j0 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t0
private theorem n2390_0_0j1 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t1
private theorem n2390_0_0j2 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t2
private theorem n2390_0_0j3 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t3
private theorem n2390_0_0j5 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t5
private theorem n2390_0_0j6 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2390_0_0v (fun _ => activeSpan123) n2390_0_0t6
private theorem n2390_0_0j7 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t7
private theorem n2390_0_0j8 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t8
private theorem n2390_0_0j9 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2390_0_0v (by simp) n2390_0_0t9
private theorem n2390_0_0j4 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2390_valid endpointValue2391_valid endpointPass2390_4
private theorem n2390_0_0j10 : SpanFeatureComponent (atomOwner ⟨2390,by decide⟩) 123 (⟨3963,6400,by decide,by decide⟩ : ℚ) (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2390_valid endpointValue2391_valid endpointPass2390_10
theorem atomReplay2390 : Numerics.SpanFeatureBounds (atomOwner ⟨2390,by decide⟩) (atomSpan ⟨2390,by decide⟩) (atomLeft ⟨2390,by decide⟩) (atomRight ⟨2390,by decide⟩) := by
  have hs : atomSpan ⟨2390,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2390,by decide⟩ = (⟨3963,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2390,by decide⟩ = (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2390_0_0j0
  · exact n2390_0_0j1
  · exact n2390_0_0j2
  · exact n2390_0_0j3
  · exact n2390_0_0j4
  · exact n2390_0_0j5
  · exact n2390_0_0j6
  · exact n2390_0_0j7
  · exact n2390_0_0j8
  · exact n2390_0_0j9
  · exact n2390_0_0j10
private theorem n2391_0_0j0 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t0
private theorem n2391_0_0j1 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t1
private theorem n2391_0_0j2 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t2
private theorem n2391_0_0j3 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t3
private theorem n2391_0_0j5 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t5
private theorem n2391_0_0j6 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2391_0_0v (fun _ => activeSpan123) n2391_0_0t6
private theorem n2391_0_0j7 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t7
private theorem n2391_0_0j8 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t8
private theorem n2391_0_0j9 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2391_0_0v (by simp) n2391_0_0t9
private theorem n2391_0_0j4 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2391_valid endpointValue2392_valid endpointPass2391_4
private theorem n2391_0_0j10 : SpanFeatureComponent (atomOwner ⟨2391,by decide⟩) 123 (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) (⟨438296687,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2391_valid endpointValue2392_valid endpointPass2391_10
theorem atomReplay2391 : Numerics.SpanFeatureBounds (atomOwner ⟨2391,by decide⟩) (atomSpan ⟨2391,by decide⟩) (atomLeft ⟨2391,by decide⟩) (atomRight ⟨2391,by decide⟩) := by
  have hs : atomSpan ⟨2391,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2391,by decide⟩ = (⟨3506291423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2391,by decide⟩ = (⟨438296687,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2391_0_0j0
  · exact n2391_0_0j1
  · exact n2391_0_0j2
  · exact n2391_0_0j3
  · exact n2391_0_0j4
  · exact n2391_0_0j5
  · exact n2391_0_0j6
  · exact n2391_0_0j7
  · exact n2391_0_0j8
  · exact n2391_0_0j9
  · exact n2391_0_0j10
private theorem n2392_0_0j0 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t0
private theorem n2392_0_0j1 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t1
private theorem n2392_0_0j2 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t2
private theorem n2392_0_0j3 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t3
private theorem n2392_0_0j5 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t5
private theorem n2392_0_0j6 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2392_0_0v (fun _ => activeSpan123) n2392_0_0t6
private theorem n2392_0_0j7 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t7
private theorem n2392_0_0j8 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t8
private theorem n2392_0_0j9 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2392_0_0v (by simp) n2392_0_0t9
private theorem n2392_0_0j4 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2392_valid endpointValue2393_valid endpointPass2392_4
private theorem n2392_0_0j10 : SpanFeatureComponent (atomOwner ⟨2392,by decide⟩) 123 (⟨438296687,707788800,by decide,by decide⟩ : ℚ) (⟨129868703,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2392_valid endpointValue2393_valid endpointPass2392_10
theorem atomReplay2392 : Numerics.SpanFeatureBounds (atomOwner ⟨2392,by decide⟩) (atomSpan ⟨2392,by decide⟩) (atomLeft ⟨2392,by decide⟩) (atomRight ⟨2392,by decide⟩) := by
  have hs : atomSpan ⟨2392,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2392,by decide⟩ = (⟨438296687,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2392,by decide⟩ = (⟨129868703,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2392_0_0j0
  · exact n2392_0_0j1
  · exact n2392_0_0j2
  · exact n2392_0_0j3
  · exact n2392_0_0j4
  · exact n2392_0_0j5
  · exact n2392_0_0j6
  · exact n2392_0_0j7
  · exact n2392_0_0j8
  · exact n2392_0_0j9
  · exact n2392_0_0j10
private theorem n2393_0_0j0 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t0
private theorem n2393_0_0j1 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t1
private theorem n2393_0_0j2 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t2
private theorem n2393_0_0j3 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t3
private theorem n2393_0_0j5 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t5
private theorem n2393_0_0j6 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2393_0_0v (fun _ => activeSpan123) n2393_0_0t6
private theorem n2393_0_0j7 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t7
private theorem n2393_0_0j8 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t8
private theorem n2393_0_0j9 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2393_0_0v (by simp) n2393_0_0t9
private theorem n2393_0_0j4 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2393_valid endpointValue2394_valid endpointPass2393_4
private theorem n2393_0_0j10 : SpanFeatureComponent (atomOwner ⟨2393,by decide⟩) 123 (⟨129868703,209715200,by decide,by decide⟩ : ℚ) (⟨54789623,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2393_valid endpointValue2394_valid endpointPass2393_10
theorem atomReplay2393 : Numerics.SpanFeatureBounds (atomOwner ⟨2393,by decide⟩) (atomSpan ⟨2393,by decide⟩) (atomLeft ⟨2393,by decide⟩) (atomRight ⟨2393,by decide⟩) := by
  have hs : atomSpan ⟨2393,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2393,by decide⟩ = (⟨129868703,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2393,by decide⟩ = (⟨54789623,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2393_0_0j0
  · exact n2393_0_0j1
  · exact n2393_0_0j2
  · exact n2393_0_0j3
  · exact n2393_0_0j4
  · exact n2393_0_0j5
  · exact n2393_0_0j6
  · exact n2393_0_0j7
  · exact n2393_0_0j8
  · exact n2393_0_0j9
  · exact n2393_0_0j10
private theorem n2394_0_0j0 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t0
private theorem n2394_0_0j1 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t1
private theorem n2394_0_0j2 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t2
private theorem n2394_0_0j3 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t3
private theorem n2394_0_0j5 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t5
private theorem n2394_0_0j6 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2394_0_0v (fun _ => activeSpan123) n2394_0_0t6
private theorem n2394_0_0j7 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t7
private theorem n2394_0_0j8 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t8
private theorem n2394_0_0j9 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2394_0_0v (by simp) n2394_0_0t9
private theorem n2394_0_0j4 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2394_valid endpointValue2395_valid endpointPass2394_4
private theorem n2394_0_0j10 : SpanFeatureComponent (atomOwner ⟨2394,by decide⟩) 123 (⟨54789623,88473600,by decide,by decide⟩ : ℚ) (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2394_valid endpointValue2395_valid endpointPass2394_10
theorem atomReplay2394 : Numerics.SpanFeatureBounds (atomOwner ⟨2394,by decide⟩) (atomSpan ⟨2394,by decide⟩) (atomLeft ⟨2394,by decide⟩) (atomRight ⟨2394,by decide⟩) := by
  have hs : atomSpan ⟨2394,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2394,by decide⟩ = (⟨54789623,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2394,by decide⟩ = (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2394_0_0j0
  · exact n2394_0_0j1
  · exact n2394_0_0j2
  · exact n2394_0_0j3
  · exact n2394_0_0j4
  · exact n2394_0_0j5
  · exact n2394_0_0j6
  · exact n2394_0_0j7
  · exact n2394_0_0j8
  · exact n2394_0_0j9
  · exact n2394_0_0j10
private theorem n2395_0_0j0 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t0
private theorem n2395_0_0j1 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t1
private theorem n2395_0_0j2 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t2
private theorem n2395_0_0j3 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t3
private theorem n2395_0_0j5 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t5
private theorem n2395_0_0j6 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2395_0_0v (fun _ => activeSpan123) n2395_0_0t6
private theorem n2395_0_0j7 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t7
private theorem n2395_0_0j8 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t8
private theorem n2395_0_0j9 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2395_0_0v (by simp) n2395_0_0t9
private theorem n2395_0_0j4 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2395_valid endpointValue2396_valid endpointPass2395_4
private theorem n2395_0_0j10 : SpanFeatureComponent (atomOwner ⟨2395,by decide⟩) 123 (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) (⟨16234703,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2395_valid endpointValue2396_valid endpointPass2395_10
theorem atomReplay2395 : Numerics.SpanFeatureBounds (atomOwner ⟨2395,by decide⟩) (atomSpan ⟨2395,by decide⟩) (atomLeft ⟨2395,by decide⟩) (atomRight ⟨2395,by decide⟩) := by
  have hs : atomSpan ⟨2395,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2395,by decide⟩ = (⟨3506616163,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2395,by decide⟩ = (⟨16234703,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2395_0_0j0
  · exact n2395_0_0j1
  · exact n2395_0_0j2
  · exact n2395_0_0j3
  · exact n2395_0_0j4
  · exact n2395_0_0j5
  · exact n2395_0_0j6
  · exact n2395_0_0j7
  · exact n2395_0_0j8
  · exact n2395_0_0j9
  · exact n2395_0_0j10
private theorem n2396_0_0j0 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t0
private theorem n2396_0_0j1 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t1
private theorem n2396_0_0j2 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t2
private theorem n2396_0_0j3 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t3
private theorem n2396_0_0j5 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t5
private theorem n2396_0_0j6 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2396_0_0v (fun _ => activeSpan123) n2396_0_0t6
private theorem n2396_0_0j7 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t7
private theorem n2396_0_0j8 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t8
private theorem n2396_0_0j9 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2396_0_0v (by simp) n2396_0_0t9
private theorem n2396_0_0j4 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2396_valid endpointValue2397_valid endpointPass2396_4
private theorem n2396_0_0j10 : SpanFeatureComponent (atomOwner ⟨2396,by decide⟩) 123 (⟨16234703,26214400,by decide,by decide⟩ : ℚ) (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2396_valid endpointValue2397_valid endpointPass2396_10
theorem atomReplay2396 : Numerics.SpanFeatureBounds (atomOwner ⟨2396,by decide⟩) (atomSpan ⟨2396,by decide⟩) (atomLeft ⟨2396,by decide⟩) (atomRight ⟨2396,by decide⟩) := by
  have hs : atomSpan ⟨2396,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2396,by decide⟩ = (⟨16234703,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2396,by decide⟩ = (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2396_0_0j0
  · exact n2396_0_0j1
  · exact n2396_0_0j2
  · exact n2396_0_0j3
  · exact n2396_0_0j4
  · exact n2396_0_0j5
  · exact n2396_0_0j6
  · exact n2396_0_0j7
  · exact n2396_0_0j8
  · exact n2396_0_0j9
  · exact n2396_0_0j10
private theorem n2397_0_0j0 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t0
private theorem n2397_0_0j1 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t1
private theorem n2397_0_0j2 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t2
private theorem n2397_0_0j3 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t3
private theorem n2397_0_0j5 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t5
private theorem n2397_0_0j6 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2397_0_0v (fun _ => activeSpan123) n2397_0_0t6
private theorem n2397_0_0j7 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t7
private theorem n2397_0_0j8 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t8
private theorem n2397_0_0j9 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2397_0_0v (by simp) n2397_0_0t9
private theorem n2397_0_0j4 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2397_valid endpointValue2398_valid endpointPass2397_4
private theorem n2397_0_0j10 : SpanFeatureComponent (atomOwner ⟨2397,by decide⟩) 123 (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) (⟨6849323,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2397_valid endpointValue2398_valid endpointPass2397_10
theorem atomReplay2397 : Numerics.SpanFeatureBounds (atomOwner ⟨2397,by decide⟩) (atomSpan ⟨2397,by decide⟩) (atomLeft ⟨2397,by decide⟩) (atomRight ⟨2397,by decide⟩) := by
  have hs : atomSpan ⟨2397,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2397,by decide⟩ = (⟨3506774921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2397,by decide⟩ = (⟨6849323,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2397_0_0j0
  · exact n2397_0_0j1
  · exact n2397_0_0j2
  · exact n2397_0_0j3
  · exact n2397_0_0j4
  · exact n2397_0_0j5
  · exact n2397_0_0j6
  · exact n2397_0_0j7
  · exact n2397_0_0j8
  · exact n2397_0_0j9
  · exact n2397_0_0j10
private theorem n2398_0_0j0 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t0
private theorem n2398_0_0j1 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t1
private theorem n2398_0_0j2 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t2
private theorem n2398_0_0j3 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t3
private theorem n2398_0_0j5 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t5
private theorem n2398_0_0j6 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2398_0_0v (fun _ => activeSpan123) n2398_0_0t6
private theorem n2398_0_0j7 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t7
private theorem n2398_0_0j8 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t8
private theorem n2398_0_0j9 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2398_0_0v (by simp) n2398_0_0t9
private theorem n2398_0_0j4 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2398_valid endpointValue2399_valid endpointPass2398_4
private theorem n2398_0_0j10 : SpanFeatureComponent (atomOwner ⟨2398,by decide⟩) 123 (⟨6849323,11059200,by decide,by decide⟩ : ℚ) (⟨129886341,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2398_valid endpointValue2399_valid endpointPass2398_10
theorem atomReplay2398 : Numerics.SpanFeatureBounds (atomOwner ⟨2398,by decide⟩) (atomSpan ⟨2398,by decide⟩) (atomLeft ⟨2398,by decide⟩) (atomRight ⟨2398,by decide⟩) := by
  have hs : atomSpan ⟨2398,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2398,by decide⟩ = (⟨6849323,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2398,by decide⟩ = (⟨129886341,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2398_0_0j0
  · exact n2398_0_0j1
  · exact n2398_0_0j2
  · exact n2398_0_0j3
  · exact n2398_0_0j4
  · exact n2398_0_0j5
  · exact n2398_0_0j6
  · exact n2398_0_0j7
  · exact n2398_0_0j8
  · exact n2398_0_0j9
  · exact n2398_0_0j10
private theorem n2399_0_0j0 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t0
private theorem n2399_0_0j1 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t1
private theorem n2399_0_0j2 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t2
private theorem n2399_0_0j3 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t3
private theorem n2399_0_0j5 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t5
private theorem n2399_0_0j6 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2399_0_0v (fun _ => activeSpan123) n2399_0_0t6
private theorem n2399_0_0j7 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t7
private theorem n2399_0_0j8 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t8
private theorem n2399_0_0j9 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2399_0_0v (by simp) n2399_0_0t9
private theorem n2399_0_0j4 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2399_valid endpointValue2400_valid endpointPass2399_4
private theorem n2399_0_0j10 : SpanFeatureComponent (atomOwner ⟨2399,by decide⟩) 123 (⟨129886341,209715200,by decide,by decide⟩ : ℚ) (⟨438376051,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2399_valid endpointValue2400_valid endpointPass2399_10
theorem atomReplay2399 : Numerics.SpanFeatureBounds (atomOwner ⟨2399,by decide⟩) (atomSpan ⟨2399,by decide⟩) (atomLeft ⟨2399,by decide⟩) (atomRight ⟨2399,by decide⟩) := by
  have hs : atomSpan ⟨2399,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2399,by decide⟩ = (⟨129886341,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2399,by decide⟩ = (⟨438376051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2399_0_0j0
  · exact n2399_0_0j1
  · exact n2399_0_0j2
  · exact n2399_0_0j3
  · exact n2399_0_0j4
  · exact n2399_0_0j5
  · exact n2399_0_0j6
  · exact n2399_0_0j7
  · exact n2399_0_0j8
  · exact n2399_0_0j9
  · exact n2399_0_0j10

theorem replayPart74 : CoversIndices AtomReplayed 2368 2400 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2368 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2368
  · intro h
    exact atomReplay2369
  · intro h
    exact atomReplay2370
  · intro h
    exact atomReplay2371
  · intro h
    exact atomReplay2372
  · intro h
    exact atomReplay2373
  · intro h
    exact atomReplay2374
  · intro h
    exact atomReplay2375
  · intro h
    exact atomReplay2376
  · intro h
    exact atomReplay2377
  · intro h
    exact atomReplay2378
  · intro h
    exact atomReplay2379
  · intro h
    exact atomReplay2380
  · intro h
    exact atomReplay2381
  · intro h
    exact atomReplay2382
  · intro h
    exact atomReplay2383
  · intro h
    exact atomReplay2384
  · intro h
    exact atomReplay2385
  · intro h
    exact atomReplay2386
  · intro h
    exact atomReplay2387
  · intro h
    exact atomReplay2388
  · intro h
    exact atomReplay2389
  · intro h
    exact atomReplay2390
  · intro h
    exact atomReplay2391
  · intro h
    exact atomReplay2392
  · intro h
    exact atomReplay2393
  · intro h
    exact atomReplay2394
  · intro h
    exact atomReplay2395
  · intro h
    exact atomReplay2396
  · intro h
    exact atomReplay2397
  · intro h
    exact atomReplay2398
  · intro h
    exact atomReplay2399
end Frankl.CertificateFeature
