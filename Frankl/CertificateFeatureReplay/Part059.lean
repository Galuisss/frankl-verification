import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part059
import Frankl.CertificateFeatureReplay.Part057
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1888_0_0j0 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t0
private theorem n1888_0_0j1 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t1
private theorem n1888_0_0j2 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t2
private theorem n1888_0_0j3 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t3
private theorem n1888_0_0j5 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t5
private theorem n1888_0_0j6 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1888_0_0v (fun _ => activeSpan123) n1888_0_0t6
private theorem n1888_0_0j7 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t7
private theorem n1888_0_0j8 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t8
private theorem n1888_0_0j9 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1888_0_0v (by simp) n1888_0_0t9
private theorem n1888_0_0j4 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1888_valid endpointValue1889_valid endpointPass1888_4
private theorem n1888_0_0j10 : SpanFeatureComponent (atomOwner ⟨1888,by decide⟩) 123 (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) (⟨16124131,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1888_valid endpointValue1889_valid endpointPass1888_10
theorem atomReplay1888 : Numerics.SpanFeatureBounds (atomOwner ⟨1888,by decide⟩) (atomSpan ⟨1888,by decide⟩) (atomLeft ⟨1888,by decide⟩) (atomRight ⟨1888,by decide⟩) := by
  have hs : atomSpan ⟨1888,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1888,by decide⟩ = (⟨3482780923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1888,by decide⟩ = (⟨16124131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1888_0_0j0
  · exact n1888_0_0j1
  · exact n1888_0_0j2
  · exact n1888_0_0j3
  · exact n1888_0_0j4
  · exact n1888_0_0j5
  · exact n1888_0_0j6
  · exact n1888_0_0j7
  · exact n1888_0_0j8
  · exact n1888_0_0j9
  · exact n1888_0_0j10
private theorem n1889_0_0j0 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t0
private theorem n1889_0_0j1 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t1
private theorem n1889_0_0j2 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t2
private theorem n1889_0_0j3 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t3
private theorem n1889_0_0j5 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t5
private theorem n1889_0_0j6 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1889_0_0v (fun _ => activeSpan123) n1889_0_0t6
private theorem n1889_0_0j7 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t7
private theorem n1889_0_0j8 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t8
private theorem n1889_0_0j9 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1889_0_0v (by simp) n1889_0_0t9
private theorem n1889_0_0j4 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1889_valid endpointValue1890_valid endpointPass1889_4
private theorem n1889_0_0j10 : SpanFeatureComponent (atomOwner ⟨1889,by decide⟩) 123 (⟨16124131,26214400,by decide,by decide⟩ : ℚ) (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1889_valid endpointValue1890_valid endpointPass1889_10
theorem atomReplay1889 : Numerics.SpanFeatureBounds (atomOwner ⟨1889,by decide⟩) (atomSpan ⟨1889,by decide⟩) (atomLeft ⟨1889,by decide⟩) (atomRight ⟨1889,by decide⟩) := by
  have hs : atomSpan ⟨1889,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1889,by decide⟩ = (⟨16124131,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1889,by decide⟩ = (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1889_0_0j0
  · exact n1889_0_0j1
  · exact n1889_0_0j2
  · exact n1889_0_0j3
  · exact n1889_0_0j4
  · exact n1889_0_0j5
  · exact n1889_0_0j6
  · exact n1889_0_0j7
  · exact n1889_0_0j8
  · exact n1889_0_0j9
  · exact n1889_0_0j10
private theorem n1890_0_0j0 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t0
private theorem n1890_0_0j1 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t1
private theorem n1890_0_0j2 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t2
private theorem n1890_0_0j3 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t3
private theorem n1890_0_0j5 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t5
private theorem n1890_0_0j6 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1890_0_0v (fun _ => activeSpan123) n1890_0_0t6
private theorem n1890_0_0j7 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t7
private theorem n1890_0_0j8 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t8
private theorem n1890_0_0j9 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1890_0_0v (by simp) n1890_0_0t9
private theorem n1890_0_0j4 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1890_valid endpointValue1891_valid endpointPass1890_4
private theorem n1890_0_0j10 : SpanFeatureComponent (atomOwner ⟨1890,by decide⟩) 123 (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1890_valid endpointValue1891_valid endpointPass1890_10
theorem atomReplay1890 : Numerics.SpanFeatureBounds (atomOwner ⟨1890,by decide⟩) (atomSpan ⟨1890,by decide⟩) (atomLeft ⟨1890,by decide⟩) (atomRight ⟨1890,by decide⟩) := by
  have hs : atomSpan ⟨1890,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1890,by decide⟩ = (⟨27862626779,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1890,by decide⟩ = (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1890_0_0j0
  · exact n1890_0_0j1
  · exact n1890_0_0j2
  · exact n1890_0_0j3
  · exact n1890_0_0j4
  · exact n1890_0_0j5
  · exact n1890_0_0j6
  · exact n1890_0_0j7
  · exact n1890_0_0j8
  · exact n1890_0_0j9
  · exact n1890_0_0j10
private theorem n1891_0_0j0 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t0
private theorem n1891_0_0j1 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t1
private theorem n1891_0_0j2 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t2
private theorem n1891_0_0j3 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t3
private theorem n1891_0_0j5 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t5
private theorem n1891_0_0j6 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1891_0_0v (fun _ => activeSpan123) n1891_0_0t6
private theorem n1891_0_0j7 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t7
private theorem n1891_0_0j8 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t8
private theorem n1891_0_0j9 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1891_0_0v (by simp) n1891_0_0t9
private theorem n1891_0_0j4 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1891_valid endpointValue1892_valid endpointPass1891_4
private theorem n1891_0_0j10 : SpanFeatureComponent (atomOwner ⟨1891,by decide⟩) 123 (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) (⟨106289,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1891_valid endpointValue1892_valid endpointPass1891_10
theorem atomReplay1891 : Numerics.SpanFeatureBounds (atomOwner ⟨1891,by decide⟩) (atomSpan ⟨1891,by decide⟩) (atomLeft ⟨1891,by decide⟩) (atomRight ⟨1891,by decide⟩) := by
  have hs : atomSpan ⟨1891,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1891,by decide⟩ = (⟨3482844641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1891,by decide⟩ = (⟨106289,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1891_0_0j0
  · exact n1891_0_0j1
  · exact n1891_0_0j2
  · exact n1891_0_0j3
  · exact n1891_0_0j4
  · exact n1891_0_0j5
  · exact n1891_0_0j6
  · exact n1891_0_0j7
  · exact n1891_0_0j8
  · exact n1891_0_0j9
  · exact n1891_0_0j10
private theorem n1892_0_0j0 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t0
private theorem n1892_0_0j1 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t1
private theorem n1892_0_0j2 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t2
private theorem n1892_0_0j3 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t3
private theorem n1892_0_0j5 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t5
private theorem n1892_0_0j6 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1892_0_0v (fun _ => activeSpan123) n1892_0_0t6
private theorem n1892_0_0j7 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t7
private theorem n1892_0_0j8 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t8
private theorem n1892_0_0j9 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1892_0_0v (by simp) n1892_0_0t9
private theorem n1892_0_0j4 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1892_valid endpointValue1893_valid endpointPass1892_4
private theorem n1892_0_0j10 : SpanFeatureComponent (atomOwner ⟨1892,by decide⟩) 123 (⟨106289,172800,by decide,by decide⟩ : ℚ) (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1892_valid endpointValue1893_valid endpointPass1892_10
theorem atomReplay1892 : Numerics.SpanFeatureBounds (atomOwner ⟨1892,by decide⟩) (atomSpan ⟨1892,by decide⟩) (atomLeft ⟨1892,by decide⟩) (atomRight ⟨1892,by decide⟩) := by
  have hs : atomSpan ⟨1892,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1892,by decide⟩ = (⟨106289,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1892,by decide⟩ = (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1892_0_0j0
  · exact n1892_0_0j1
  · exact n1892_0_0j2
  · exact n1892_0_0j3
  · exact n1892_0_0j4
  · exact n1892_0_0j5
  · exact n1892_0_0j6
  · exact n1892_0_0j7
  · exact n1892_0_0j8
  · exact n1892_0_0j9
  · exact n1892_0_0j10
private theorem n1893_0_0j0 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t0
private theorem n1893_0_0j1 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t1
private theorem n1893_0_0j2 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t2
private theorem n1893_0_0j3 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t3
private theorem n1893_0_0j5 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t5
private theorem n1893_0_0j6 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1893_0_0v (fun _ => activeSpan123) n1893_0_0t6
private theorem n1893_0_0j7 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t7
private theorem n1893_0_0j8 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t8
private theorem n1893_0_0j9 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1893_0_0v (by simp) n1893_0_0t9
private theorem n1893_0_0j4 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1893_valid endpointValue1894_valid endpointPass1893_4
private theorem n1893_0_0j10 : SpanFeatureComponent (atomOwner ⟨1893,by decide⟩) 123 (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) (⟨128996749,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1893_valid endpointValue1894_valid endpointPass1893_10
theorem atomReplay1893 : Numerics.SpanFeatureBounds (atomOwner ⟨1893,by decide⟩) (atomSpan ⟨1893,by decide⟩) (atomLeft ⟨1893,by decide⟩) (atomRight ⟨1893,by decide⟩) := by
  have hs : atomSpan ⟨1893,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1893,by decide⟩ = (⟨27863159743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1893,by decide⟩ = (⟨128996749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1893_0_0j0
  · exact n1893_0_0j1
  · exact n1893_0_0j2
  · exact n1893_0_0j3
  · exact n1893_0_0j4
  · exact n1893_0_0j5
  · exact n1893_0_0j6
  · exact n1893_0_0j7
  · exact n1893_0_0j8
  · exact n1893_0_0j9
  · exact n1893_0_0j10
private theorem n1894_0_0j0 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t0
private theorem n1894_0_0j1 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t1
private theorem n1894_0_0j2 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t2
private theorem n1894_0_0j3 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t3
private theorem n1894_0_0j5 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t5
private theorem n1894_0_0j6 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1894_0_0v (fun _ => activeSpan123) n1894_0_0t6
private theorem n1894_0_0j7 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t7
private theorem n1894_0_0j8 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t8
private theorem n1894_0_0j9 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1894_0_0v (by simp) n1894_0_0t9
private theorem n1894_0_0j4 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1894_valid endpointValue1895_valid endpointPass1894_4
private theorem n1894_0_0j10 : SpanFeatureComponent (atomOwner ⟨1894,by decide⟩) 123 (⟨128996749,209715200,by decide,by decide⟩ : ℚ) (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1894_valid endpointValue1895_valid endpointPass1894_10
theorem atomReplay1894 : Numerics.SpanFeatureBounds (atomOwner ⟨1894,by decide⟩) (atomSpan ⟨1894,by decide⟩) (atomLeft ⟨1894,by decide⟩) (atomRight ⟨1894,by decide⟩) := by
  have hs : atomSpan ⟨1894,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1894,by decide⟩ = (⟨128996749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1894,by decide⟩ = (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1894_0_0j0
  · exact n1894_0_0j1
  · exact n1894_0_0j2
  · exact n1894_0_0j3
  · exact n1894_0_0j4
  · exact n1894_0_0j5
  · exact n1894_0_0j6
  · exact n1894_0_0j7
  · exact n1894_0_0j8
  · exact n1894_0_0j9
  · exact n1894_0_0j10
private theorem n1895_0_0j0 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t0
private theorem n1895_0_0j1 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t1
private theorem n1895_0_0j2 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t2
private theorem n1895_0_0j3 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t3
private theorem n1895_0_0j5 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t5
private theorem n1895_0_0j6 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1895_0_0v (fun _ => activeSpan123) n1895_0_0t6
private theorem n1895_0_0j7 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t7
private theorem n1895_0_0j8 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t8
private theorem n1895_0_0j9 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1895_0_0v (by simp) n1895_0_0t9
private theorem n1895_0_0j4 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1895_valid endpointValue1896_valid endpointPass1895_4
private theorem n1895_0_0j10 : SpanFeatureComponent (atomOwner ⟨1895,by decide⟩) 123 (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) (⟨435368431,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1895_valid endpointValue1896_valid endpointPass1895_10
theorem atomReplay1895 : Numerics.SpanFeatureBounds (atomOwner ⟨1895,by decide⟩) (atomSpan ⟨1895,by decide⟩) (atomLeft ⟨1895,by decide⟩) (atomRight ⟨1895,by decide⟩) := by
  have hs : atomSpan ⟨1895,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1895,by decide⟩ = (⟨27863437733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1895,by decide⟩ = (⟨435368431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1895_0_0j0
  · exact n1895_0_0j1
  · exact n1895_0_0j2
  · exact n1895_0_0j3
  · exact n1895_0_0j4
  · exact n1895_0_0j5
  · exact n1895_0_0j6
  · exact n1895_0_0j7
  · exact n1895_0_0j8
  · exact n1895_0_0j9
  · exact n1895_0_0j10
private theorem n1896_0_0j0 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t0
private theorem n1896_0_0j1 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t1
private theorem n1896_0_0j2 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t2
private theorem n1896_0_0j3 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t3
private theorem n1896_0_0j5 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t5
private theorem n1896_0_0j6 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1896_0_0v (fun _ => activeSpan123) n1896_0_0t6
private theorem n1896_0_0j7 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t7
private theorem n1896_0_0j8 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t8
private theorem n1896_0_0j9 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1896_0_0v (by simp) n1896_0_0t9
private theorem n1896_0_0j4 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1896_valid endpointValue1897_valid endpointPass1896_4
private theorem n1896_0_0j10 : SpanFeatureComponent (atomOwner ⟨1896,by decide⟩) 123 (⟨435368431,707788800,by decide,by decide⟩ : ℚ) (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1896_valid endpointValue1897_valid endpointPass1896_10
theorem atomReplay1896 : Numerics.SpanFeatureBounds (atomOwner ⟨1896,by decide⟩) (atomSpan ⟨1896,by decide⟩) (atomLeft ⟨1896,by decide⟩) (atomRight ⟨1896,by decide⟩) := by
  have hs : atomSpan ⟨1896,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1896,by decide⟩ = (⟨435368431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1896,by decide⟩ = (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1896_0_0j0
  · exact n1896_0_0j1
  · exact n1896_0_0j2
  · exact n1896_0_0j3
  · exact n1896_0_0j4
  · exact n1896_0_0j5
  · exact n1896_0_0j6
  · exact n1896_0_0j7
  · exact n1896_0_0j8
  · exact n1896_0_0j9
  · exact n1896_0_0j10
private theorem n1897_0_0j0 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t0
private theorem n1897_0_0j1 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t1
private theorem n1897_0_0j2 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t2
private theorem n1897_0_0j3 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t3
private theorem n1897_0_0j5 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t5
private theorem n1897_0_0j6 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1897_0_0v (fun _ => activeSpan123) n1897_0_0t6
private theorem n1897_0_0j7 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t7
private theorem n1897_0_0j8 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t8
private theorem n1897_0_0j9 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1897_0_0v (by simp) n1897_0_0t9
private theorem n1897_0_0j4 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1897_valid endpointValue1898_valid endpointPass1897_4
private theorem n1897_0_0j10 : SpanFeatureComponent (atomOwner ⟨1897,by decide⟩) 123 (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1897_valid endpointValue1898_valid endpointPass1897_10
theorem atomReplay1897 : Numerics.SpanFeatureBounds (atomOwner ⟨1897,by decide⟩) (atomSpan ⟨1897,by decide⟩) (atomLeft ⟨1897,by decide⟩) (atomRight ⟨1897,by decide⟩) := by
  have hs : atomSpan ⟨1897,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1897,by decide⟩ = (⟨1031989753,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1897,by decide⟩ = (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1897_0_0j0
  · exact n1897_0_0j1
  · exact n1897_0_0j2
  · exact n1897_0_0j3
  · exact n1897_0_0j4
  · exact n1897_0_0j5
  · exact n1897_0_0j6
  · exact n1897_0_0j7
  · exact n1897_0_0j8
  · exact n1897_0_0j9
  · exact n1897_0_0j10
private theorem n1898_0_0j0 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t0
private theorem n1898_0_0j1 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t1
private theorem n1898_0_0j2 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t2
private theorem n1898_0_0j3 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t3
private theorem n1898_0_0j5 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t5
private theorem n1898_0_0j6 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1898_0_0v (fun _ => activeSpan123) n1898_0_0t6
private theorem n1898_0_0j7 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t7
private theorem n1898_0_0j8 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t8
private theorem n1898_0_0j9 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1898_0_0v (by simp) n1898_0_0t9
private theorem n1898_0_0j4 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1898_valid endpointValue1899_valid endpointPass1898_4
private theorem n1898_0_0j10 : SpanFeatureComponent (atomOwner ⟨1898,by decide⟩) 123 (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1898_valid endpointValue1899_valid endpointPass1898_10
theorem atomReplay1898 : Numerics.SpanFeatureBounds (atomOwner ⟨1898,by decide⟩) (atomSpan ⟨1898,by decide⟩) (atomLeft ⟨1898,by decide⟩) (atomRight ⟨1898,by decide⟩) := by
  have hs : atomSpan ⟨1898,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1898,by decide⟩ = (⟨3482983621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1898,by decide⟩ = (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1898_0_0j0
  · exact n1898_0_0j1
  · exact n1898_0_0j2
  · exact n1898_0_0j3
  · exact n1898_0_0j4
  · exact n1898_0_0j5
  · exact n1898_0_0j6
  · exact n1898_0_0j7
  · exact n1898_0_0j8
  · exact n1898_0_0j9
  · exact n1898_0_0j10
private theorem n1899_0_0j0 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t0
private theorem n1899_0_0j1 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t1
private theorem n1899_0_0j2 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t2
private theorem n1899_0_0j3 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t3
private theorem n1899_0_0j5 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t5
private theorem n1899_0_0j6 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1899_0_0v (fun _ => activeSpan123) n1899_0_0t6
private theorem n1899_0_0j7 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t7
private theorem n1899_0_0j8 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t8
private theorem n1899_0_0j9 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1899_0_0v (by simp) n1899_0_0t9
private theorem n1899_0_0j4 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1899_valid endpointValue1900_valid endpointPass1899_4
private theorem n1899_0_0j10 : SpanFeatureComponent (atomOwner ⟨1899,by decide⟩) 123 (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) (⟨2015637,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1899_valid endpointValue1900_valid endpointPass1899_10
theorem atomReplay1899 : Numerics.SpanFeatureBounds (atomOwner ⟨1899,by decide⟩) (atomSpan ⟨1899,by decide⟩) (atomLeft ⟨1899,by decide⟩) (atomRight ⟨1899,by decide⟩) := by
  have hs : atomSpan ⟨1899,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1899,by decide⟩ = (⟨27864016489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1899,by decide⟩ = (⟨2015637,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1899_0_0j0
  · exact n1899_0_0j1
  · exact n1899_0_0j2
  · exact n1899_0_0j3
  · exact n1899_0_0j4
  · exact n1899_0_0j5
  · exact n1899_0_0j6
  · exact n1899_0_0j7
  · exact n1899_0_0j8
  · exact n1899_0_0j9
  · exact n1899_0_0j10
private theorem n1900_0_0j0 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t0
private theorem n1900_0_0j1 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t1
private theorem n1900_0_0j2 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t2
private theorem n1900_0_0j3 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t3
private theorem n1900_0_0j5 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t5
private theorem n1900_0_0j6 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1900_0_0v (fun _ => activeSpan123) n1900_0_0t6
private theorem n1900_0_0j7 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t7
private theorem n1900_0_0j8 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t8
private theorem n1900_0_0j9 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1900_0_0v (by simp) n1900_0_0t9
private theorem n1900_0_0j4 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1900_valid endpointValue1901_valid endpointPass1900_4
private theorem n1900_0_0j10 : SpanFeatureComponent (atomOwner ⟨1900,by decide⟩) 123 (⟨2015637,3276800,by decide,by decide⟩ : ℚ) (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1900_valid endpointValue1901_valid endpointPass1900_10
theorem atomReplay1900 : Numerics.SpanFeatureBounds (atomOwner ⟨1900,by decide⟩) (atomSpan ⟨1900,by decide⟩) (atomLeft ⟨1900,by decide⟩) (atomRight ⟨1900,by decide⟩) := by
  have hs : atomSpan ⟨1900,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1900,by decide⟩ = (⟨2015637,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1900,by decide⟩ = (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1900_0_0j0
  · exact n1900_0_0j1
  · exact n1900_0_0j2
  · exact n1900_0_0j3
  · exact n1900_0_0j4
  · exact n1900_0_0j5
  · exact n1900_0_0j6
  · exact n1900_0_0j7
  · exact n1900_0_0j8
  · exact n1900_0_0j9
  · exact n1900_0_0j10
private theorem n1901_0_0j0 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t0
private theorem n1901_0_0j1 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t1
private theorem n1901_0_0j2 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t2
private theorem n1901_0_0j3 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t3
private theorem n1901_0_0j5 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t5
private theorem n1901_0_0j6 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1901_0_0v (fun _ => activeSpan123) n1901_0_0t6
private theorem n1901_0_0j7 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t7
private theorem n1901_0_0j8 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t8
private theorem n1901_0_0j9 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1901_0_0v (by simp) n1901_0_0t9
private theorem n1901_0_0j4 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1901_valid endpointValue1902_valid endpointPass1901_4
private theorem n1901_0_0j10 : SpanFeatureComponent (atomOwner ⟨1901,by decide⟩) 123 (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1901_valid endpointValue1902_valid endpointPass1901_10
theorem atomReplay1901 : Numerics.SpanFeatureBounds (atomOwner ⟨1901,by decide⟩) (atomSpan ⟨1901,by decide⟩) (atomLeft ⟨1901,by decide⟩) (atomRight ⟨1901,by decide⟩) := by
  have hs : atomSpan ⟨1901,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1901,by decide⟩ = (⟨27864317159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1901,by decide⟩ = (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1901_0_0j0
  · exact n1901_0_0j1
  · exact n1901_0_0j2
  · exact n1901_0_0j3
  · exact n1901_0_0j4
  · exact n1901_0_0j5
  · exact n1901_0_0j6
  · exact n1901_0_0j7
  · exact n1901_0_0j8
  · exact n1901_0_0j9
  · exact n1901_0_0j10
private theorem n1902_0_0j0 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t0
private theorem n1902_0_0j1 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t1
private theorem n1902_0_0j2 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t2
private theorem n1902_0_0j3 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t3
private theorem n1902_0_0j5 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t5
private theorem n1902_0_0j6 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1902_0_0v (fun _ => activeSpan123) n1902_0_0t6
private theorem n1902_0_0j7 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t7
private theorem n1902_0_0j8 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t8
private theorem n1902_0_0j9 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1902_0_0v (by simp) n1902_0_0t9
private theorem n1902_0_0j4 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1902_valid endpointValue1903_valid endpointPass1902_4
private theorem n1902_0_0j10 : SpanFeatureComponent (atomOwner ⟨1902,by decide⟩) 123 (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1902_valid endpointValue1903_valid endpointPass1902_10
theorem atomReplay1902 : Numerics.SpanFeatureBounds (atomOwner ⟨1902,by decide⟩) (atomSpan ⟨1902,by decide⟩) (atomLeft ⟨1902,by decide⟩) (atomRight ⟨1902,by decide⟩) := by
  have hs : atomSpan ⟨1902,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1902,by decide⟩ = (⟨3483058787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1902,by decide⟩ = (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1902_0_0j0
  · exact n1902_0_0j1
  · exact n1902_0_0j2
  · exact n1902_0_0j3
  · exact n1902_0_0j4
  · exact n1902_0_0j5
  · exact n1902_0_0j6
  · exact n1902_0_0j7
  · exact n1902_0_0j8
  · exact n1902_0_0j9
  · exact n1902_0_0j10
private theorem n1903_0_0j0 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t0
private theorem n1903_0_0j1 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t1
private theorem n1903_0_0j2 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t2
private theorem n1903_0_0j3 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t3
private theorem n1903_0_0j5 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t5
private theorem n1903_0_0j6 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1903_0_0v (fun _ => activeSpan123) n1903_0_0t6
private theorem n1903_0_0j7 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t7
private theorem n1903_0_0j8 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t8
private theorem n1903_0_0j9 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1903_0_0v (by simp) n1903_0_0t9
private theorem n1903_0_0j4 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1903_valid endpointValue1904_valid endpointPass1903_4
private theorem n1903_0_0j10 : SpanFeatureComponent (atomOwner ⟨1903,by decide⟩) 123 (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) (⟨435387221,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1903_valid endpointValue1904_valid endpointPass1903_10
theorem atomReplay1903 : Numerics.SpanFeatureBounds (atomOwner ⟨1903,by decide⟩) (atomSpan ⟨1903,by decide⟩) (atomLeft ⟨1903,by decide⟩) (atomRight ⟨1903,by decide⟩) := by
  have hs : atomSpan ⟨1903,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1903,by decide⟩ = (⟨1032023159,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1903,by decide⟩ = (⟨435387221,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1903_0_0j0
  · exact n1903_0_0j1
  · exact n1903_0_0j2
  · exact n1903_0_0j3
  · exact n1903_0_0j4
  · exact n1903_0_0j5
  · exact n1903_0_0j6
  · exact n1903_0_0j7
  · exact n1903_0_0j8
  · exact n1903_0_0j9
  · exact n1903_0_0j10
private theorem n1904_0_0j0 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t0
private theorem n1904_0_0j1 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t1
private theorem n1904_0_0j2 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t2
private theorem n1904_0_0j3 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t3
private theorem n1904_0_0j5 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t5
private theorem n1904_0_0j6 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1904_0_0v (fun _ => activeSpan123) n1904_0_0t6
private theorem n1904_0_0j7 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t7
private theorem n1904_0_0j8 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t8
private theorem n1904_0_0j9 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1904_0_0v (by simp) n1904_0_0t9
private theorem n1904_0_0j4 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1904_valid endpointValue1905_valid endpointPass1904_4
private theorem n1904_0_0j10 : SpanFeatureComponent (atomOwner ⟨1904,by decide⟩) 123 (⟨435387221,707788800,by decide,by decide⟩ : ℚ) (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1904_valid endpointValue1905_valid endpointPass1904_10
theorem atomReplay1904 : Numerics.SpanFeatureBounds (atomOwner ⟨1904,by decide⟩) (atomSpan ⟨1904,by decide⟩) (atomLeft ⟨1904,by decide⟩) (atomRight ⟨1904,by decide⟩) := by
  have hs : atomSpan ⟨1904,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1904,by decide⟩ = (⟨435387221,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1904,by decide⟩ = (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1904_0_0j0
  · exact n1904_0_0j1
  · exact n1904_0_0j2
  · exact n1904_0_0j3
  · exact n1904_0_0j4
  · exact n1904_0_0j5
  · exact n1904_0_0j6
  · exact n1904_0_0j7
  · exact n1904_0_0j8
  · exact n1904_0_0j9
  · exact n1904_0_0j10
private theorem n1905_0_0j0 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t0
private theorem n1905_0_0j1 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t1
private theorem n1905_0_0j2 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t2
private theorem n1905_0_0j3 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t3
private theorem n1905_0_0j5 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t5
private theorem n1905_0_0j6 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1905_0_0v (fun _ => activeSpan123) n1905_0_0t6
private theorem n1905_0_0j7 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t7
private theorem n1905_0_0j8 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t8
private theorem n1905_0_0j9 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1905_0_0v (by simp) n1905_0_0t9
private theorem n1905_0_0j4 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1905_valid endpointValue1906_valid endpointPass1905_4
private theorem n1905_0_0j10 : SpanFeatureComponent (atomOwner ⟨1905,by decide⟩) 123 (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) (⟨129005099,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1905_valid endpointValue1906_valid endpointPass1905_10
theorem atomReplay1905 : Numerics.SpanFeatureBounds (atomOwner ⟨1905,by decide⟩) (atomSpan ⟨1905,by decide⟩) (atomLeft ⟨1905,by decide⟩) (atomRight ⟨1905,by decide⟩) := by
  have hs : atomSpan ⟨1905,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1905,by decide⟩ = (⟨27864940843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1905,by decide⟩ = (⟨129005099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1905_0_0j0
  · exact n1905_0_0j1
  · exact n1905_0_0j2
  · exact n1905_0_0j3
  · exact n1905_0_0j4
  · exact n1905_0_0j5
  · exact n1905_0_0j6
  · exact n1905_0_0j7
  · exact n1905_0_0j8
  · exact n1905_0_0j9
  · exact n1905_0_0j10
private theorem n1906_0_0j0 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t0
private theorem n1906_0_0j1 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t1
private theorem n1906_0_0j2 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t2
private theorem n1906_0_0j3 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t3
private theorem n1906_0_0j5 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t5
private theorem n1906_0_0j6 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1906_0_0v (fun _ => activeSpan123) n1906_0_0t6
private theorem n1906_0_0j7 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t7
private theorem n1906_0_0j8 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t8
private theorem n1906_0_0j9 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1906_0_0v (by simp) n1906_0_0t9
private theorem n1906_0_0j4 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1906_valid endpointValue1907_valid endpointPass1906_4
private theorem n1906_0_0j10 : SpanFeatureComponent (atomOwner ⟨1906,by decide⟩) 123 (⟨129005099,209715200,by decide,by decide⟩ : ℚ) (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1906_valid endpointValue1907_valid endpointPass1906_10
theorem atomReplay1906 : Numerics.SpanFeatureBounds (atomOwner ⟨1906,by decide⟩) (atomSpan ⟨1906,by decide⟩) (atomLeft ⟨1906,by decide⟩) (atomRight ⟨1906,by decide⟩) := by
  have hs : atomSpan ⟨1906,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1906,by decide⟩ = (⟨129005099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1906,by decide⟩ = (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1906_0_0j0
  · exact n1906_0_0j1
  · exact n1906_0_0j2
  · exact n1906_0_0j3
  · exact n1906_0_0j4
  · exact n1906_0_0j5
  · exact n1906_0_0j6
  · exact n1906_0_0j7
  · exact n1906_0_0j8
  · exact n1906_0_0j9
  · exact n1906_0_0j10
private theorem n1907_0_0j0 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t0
private theorem n1907_0_0j1 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t1
private theorem n1907_0_0j2 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t2
private theorem n1907_0_0j3 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t3
private theorem n1907_0_0j5 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t5
private theorem n1907_0_0j6 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1907_0_0v (fun _ => activeSpan123) n1907_0_0t6
private theorem n1907_0_0j7 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t7
private theorem n1907_0_0j8 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t8
private theorem n1907_0_0j9 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1907_0_0v (by simp) n1907_0_0t9
private theorem n1907_0_0j4 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1907_valid endpointValue1908_valid endpointPass1907_4
private theorem n1907_0_0j10 : SpanFeatureComponent (atomOwner ⟨1907,by decide⟩) 123 (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) (⟨6803083,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1907_valid endpointValue1908_valid endpointPass1907_10
theorem atomReplay1907 : Numerics.SpanFeatureBounds (atomOwner ⟨1907,by decide⟩) (atomSpan ⟨1907,by decide⟩) (atomLeft ⟨1907,by decide⟩) (atomRight ⟨1907,by decide⟩) := by
  have hs : atomSpan ⟨1907,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1907,by decide⟩ = (⟨27865263761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1907,by decide⟩ = (⟨6803083,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1907_0_0j0
  · exact n1907_0_0j1
  · exact n1907_0_0j2
  · exact n1907_0_0j3
  · exact n1907_0_0j4
  · exact n1907_0_0j5
  · exact n1907_0_0j6
  · exact n1907_0_0j7
  · exact n1907_0_0j8
  · exact n1907_0_0j9
  · exact n1907_0_0j10
private theorem n1908_0_0j0 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t0
private theorem n1908_0_0j1 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t1
private theorem n1908_0_0j2 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t2
private theorem n1908_0_0j3 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t3
private theorem n1908_0_0j5 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t5
private theorem n1908_0_0j6 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1908_0_0v (fun _ => activeSpan123) n1908_0_0t6
private theorem n1908_0_0j7 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t7
private theorem n1908_0_0j8 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t8
private theorem n1908_0_0j9 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1908_0_0v (by simp) n1908_0_0t9
private theorem n1908_0_0j4 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1908_valid endpointValue1909_valid endpointPass1908_4
private theorem n1908_0_0j10 : SpanFeatureComponent (atomOwner ⟨1908,by decide⟩) 123 (⟨6803083,11059200,by decide,by decide⟩ : ℚ) (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1908_valid endpointValue1909_valid endpointPass1908_10
theorem atomReplay1908 : Numerics.SpanFeatureBounds (atomOwner ⟨1908,by decide⟩) (atomSpan ⟨1908,by decide⟩) (atomLeft ⟨1908,by decide⟩) (atomRight ⟨1908,by decide⟩) := by
  have hs : atomSpan ⟨1908,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1908,by decide⟩ = (⟨6803083,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1908,by decide⟩ = (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1908_0_0j0
  · exact n1908_0_0j1
  · exact n1908_0_0j2
  · exact n1908_0_0j3
  · exact n1908_0_0j4
  · exact n1908_0_0j5
  · exact n1908_0_0j6
  · exact n1908_0_0j7
  · exact n1908_0_0j8
  · exact n1908_0_0j9
  · exact n1908_0_0j10
private theorem n1909_0_0j0 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t0
private theorem n1909_0_0j1 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t1
private theorem n1909_0_0j2 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t2
private theorem n1909_0_0j3 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t3
private theorem n1909_0_0j5 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t5
private theorem n1909_0_0j6 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1909_0_0v (fun _ => activeSpan123) n1909_0_0t6
private theorem n1909_0_0j7 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t7
private theorem n1909_0_0j8 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t8
private theorem n1909_0_0j9 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1909_0_0v (by simp) n1909_0_0t9
private theorem n1909_0_0j4 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1909_valid endpointValue1910_valid endpointPass1909_4
private theorem n1909_0_0j10 : SpanFeatureComponent (atomOwner ⟨1909,by decide⟩) 123 (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1909_valid endpointValue1910_valid endpointPass1909_10
theorem atomReplay1909 : Numerics.SpanFeatureBounds (atomOwner ⟨1909,by decide⟩) (atomSpan ⟨1909,by decide⟩) (atomLeft ⟨1909,by decide⟩) (atomRight ⟨1909,by decide⟩) := by
  have hs : atomSpan ⟨1909,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1909,by decide⟩ = (⟨1032059037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1909,by decide⟩ = (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1909_0_0j0
  · exact n1909_0_0j1
  · exact n1909_0_0j2
  · exact n1909_0_0j3
  · exact n1909_0_0j4
  · exact n1909_0_0j5
  · exact n1909_0_0j6
  · exact n1909_0_0j7
  · exact n1909_0_0j8
  · exact n1909_0_0j9
  · exact n1909_0_0j10
private theorem n1910_0_0j0 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t0
private theorem n1910_0_0j1 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t1
private theorem n1910_0_0j2 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t2
private theorem n1910_0_0j3 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t3
private theorem n1910_0_0j5 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t5
private theorem n1910_0_0j6 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1910_0_0v (fun _ => activeSpan123) n1910_0_0t6
private theorem n1910_0_0j7 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t7
private theorem n1910_0_0j8 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t8
private theorem n1910_0_0j9 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1910_0_0v (by simp) n1910_0_0t9
private theorem n1910_0_0j4 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1910_valid endpointValue1911_valid endpointPass1910_4
private theorem n1910_0_0j10 : SpanFeatureComponent (atomOwner ⟨1910,by decide⟩) 123 (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1910_valid endpointValue1911_valid endpointPass1910_10
theorem atomReplay1910 : Numerics.SpanFeatureBounds (atomOwner ⟨1910,by decide⟩) (atomSpan ⟨1910,by decide⟩) (atomLeft ⟨1910,by decide⟩) (atomRight ⟨1910,by decide⟩) := by
  have hs : atomSpan ⟨1910,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1910,by decide⟩ = (⟨3483220231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1910,by decide⟩ = (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1910_0_0j0
  · exact n1910_0_0j1
  · exact n1910_0_0j2
  · exact n1910_0_0j3
  · exact n1910_0_0j4
  · exact n1910_0_0j5
  · exact n1910_0_0j6
  · exact n1910_0_0j7
  · exact n1910_0_0j8
  · exact n1910_0_0j9
  · exact n1910_0_0j10
private theorem n1911_0_0j0 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t0
private theorem n1911_0_0j1 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t1
private theorem n1911_0_0j2 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t2
private theorem n1911_0_0j3 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t3
private theorem n1911_0_0j5 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t5
private theorem n1911_0_0j6 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1911_0_0v (fun _ => activeSpan123) n1911_0_0t6
private theorem n1911_0_0j7 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t7
private theorem n1911_0_0j8 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t8
private theorem n1911_0_0j9 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1911_0_0v (by simp) n1911_0_0t9
private theorem n1911_0_0j4 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1911_valid endpointValue1912_valid endpointPass1911_4
private theorem n1911_0_0j10 : SpanFeatureComponent (atomOwner ⟨1911,by decide⟩) 123 (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) (⟨16126217,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1911_valid endpointValue1912_valid endpointPass1911_10
theorem atomReplay1911 : Numerics.SpanFeatureBounds (atomOwner ⟨1911,by decide⟩) (atomSpan ⟨1911,by decide⟩) (atomLeft ⟨1911,by decide⟩) (atomRight ⟨1911,by decide⟩) := by
  have hs : atomSpan ⟨1911,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1911,by decide⟩ = (⟨27865931509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1911,by decide⟩ = (⟨16126217,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1911_0_0j0
  · exact n1911_0_0j1
  · exact n1911_0_0j2
  · exact n1911_0_0j3
  · exact n1911_0_0j4
  · exact n1911_0_0j5
  · exact n1911_0_0j6
  · exact n1911_0_0j7
  · exact n1911_0_0j8
  · exact n1911_0_0j9
  · exact n1911_0_0j10
private theorem n1912_0_0j0 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t0
private theorem n1912_0_0j1 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t1
private theorem n1912_0_0j2 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t2
private theorem n1912_0_0j3 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t3
private theorem n1912_0_0j5 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t5
private theorem n1912_0_0j6 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1912_0_0v (fun _ => activeSpan123) n1912_0_0t6
private theorem n1912_0_0j7 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t7
private theorem n1912_0_0j8 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t8
private theorem n1912_0_0j9 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1912_0_0v (by simp) n1912_0_0t9
private theorem n1912_0_0j4 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1912_valid endpointValue1913_valid endpointPass1912_4
private theorem n1912_0_0j10 : SpanFeatureComponent (atomOwner ⟨1912,by decide⟩) 123 (⟨16126217,26214400,by decide,by decide⟩ : ℚ) (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1912_valid endpointValue1913_valid endpointPass1912_10
theorem atomReplay1912 : Numerics.SpanFeatureBounds (atomOwner ⟨1912,by decide⟩) (atomSpan ⟨1912,by decide⟩) (atomLeft ⟨1912,by decide⟩) (atomRight ⟨1912,by decide⟩) := by
  have hs : atomSpan ⟨1912,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1912,by decide⟩ = (⟨16126217,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1912,by decide⟩ = (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1912_0_0j0
  · exact n1912_0_0j1
  · exact n1912_0_0j2
  · exact n1912_0_0j3
  · exact n1912_0_0j4
  · exact n1912_0_0j5
  · exact n1912_0_0j6
  · exact n1912_0_0j7
  · exact n1912_0_0j8
  · exact n1912_0_0j9
  · exact n1912_0_0j10
private theorem n1913_0_0j0 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t0
private theorem n1913_0_0j1 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t1
private theorem n1913_0_0j2 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t2
private theorem n1913_0_0j3 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t3
private theorem n1913_0_0j5 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t5
private theorem n1913_0_0j6 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1913_0_0v (fun _ => activeSpan123) n1913_0_0t6
private theorem n1913_0_0j7 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t7
private theorem n1913_0_0j8 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t8
private theorem n1913_0_0j9 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1913_0_0v (by simp) n1913_0_0t9
private theorem n1913_0_0j4 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1913_valid endpointValue1914_valid endpointPass1913_4
private theorem n1913_0_0j10 : SpanFeatureComponent (atomOwner ⟨1913,by decide⟩) 123 (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1913_valid endpointValue1914_valid endpointPass1913_10
theorem atomReplay1913 : Numerics.SpanFeatureBounds (atomOwner ⟨1913,by decide⟩) (atomSpan ⟨1913,by decide⟩) (atomLeft ⟨1913,by decide⟩) (atomRight ⟨1913,by decide⟩) := by
  have hs : atomSpan ⟨1913,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1913,by decide⟩ = (⟨27866276243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1913,by decide⟩ = (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1913_0_0j0
  · exact n1913_0_0j1
  · exact n1913_0_0j2
  · exact n1913_0_0j3
  · exact n1913_0_0j4
  · exact n1913_0_0j5
  · exact n1913_0_0j6
  · exact n1913_0_0j7
  · exact n1913_0_0j8
  · exact n1913_0_0j9
  · exact n1913_0_0j10
private theorem n1914_0_0j0 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t0
private theorem n1914_0_0j1 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t1
private theorem n1914_0_0j2 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t2
private theorem n1914_0_0j3 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t3
private theorem n1914_0_0j5 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t5
private theorem n1914_0_0j6 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1914_0_0v (fun _ => activeSpan123) n1914_0_0t6
private theorem n1914_0_0j7 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t7
private theorem n1914_0_0j8 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t8
private theorem n1914_0_0j9 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1914_0_0v (by simp) n1914_0_0t9
private theorem n1914_0_0j4 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1914_valid endpointValue1915_valid endpointPass1914_4
private theorem n1914_0_0j10 : SpanFeatureComponent (atomOwner ⟨1914,by decide⟩) 123 (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1914_valid endpointValue1915_valid endpointPass1914_10
theorem atomReplay1914 : Numerics.SpanFeatureBounds (atomOwner ⟨1914,by decide⟩) (atomSpan ⟨1914,by decide⟩) (atomLeft ⟨1914,by decide⟩) (atomRight ⟨1914,by decide⟩) := by
  have hs : atomSpan ⟨1914,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1914,by decide⟩ = (⟨3483306413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1914,by decide⟩ = (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1914_0_0j0
  · exact n1914_0_0j1
  · exact n1914_0_0j2
  · exact n1914_0_0j3
  · exact n1914_0_0j4
  · exact n1914_0_0j5
  · exact n1914_0_0j6
  · exact n1914_0_0j7
  · exact n1914_0_0j8
  · exact n1914_0_0j9
  · exact n1914_0_0j10
private theorem n1915_0_0j0 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t0
private theorem n1915_0_0j1 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t1
private theorem n1915_0_0j2 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t2
private theorem n1915_0_0j3 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t3
private theorem n1915_0_0j5 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t5
private theorem n1915_0_0j6 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1915_0_0v (fun _ => activeSpan123) n1915_0_0t6
private theorem n1915_0_0j7 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t7
private theorem n1915_0_0j8 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t8
private theorem n1915_0_0j9 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1915_0_0v (by simp) n1915_0_0t9
private theorem n1915_0_0j4 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1915_valid endpointValue1916_valid endpointPass1915_4
private theorem n1915_0_0j10 : SpanFeatureComponent (atomOwner ⟨1915,by decide⟩) 123 (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) (⟨54427357,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1915_valid endpointValue1916_valid endpointPass1915_10
theorem atomReplay1915 : Numerics.SpanFeatureBounds (atomOwner ⟨1915,by decide⟩) (atomSpan ⟨1915,by decide⟩) (atomLeft ⟨1915,by decide⟩) (atomRight ⟨1915,by decide⟩) := by
  have hs : atomSpan ⟨1915,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1915,by decide⟩ = (⟨1032097339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1915,by decide⟩ = (⟨54427357,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1915_0_0j0
  · exact n1915_0_0j1
  · exact n1915_0_0j2
  · exact n1915_0_0j3
  · exact n1915_0_0j4
  · exact n1915_0_0j5
  · exact n1915_0_0j6
  · exact n1915_0_0j7
  · exact n1915_0_0j8
  · exact n1915_0_0j9
  · exact n1915_0_0j10
private theorem n1916_0_0j0 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t0
private theorem n1916_0_0j1 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t1
private theorem n1916_0_0j2 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t2
private theorem n1916_0_0j3 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t3
private theorem n1916_0_0j5 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t5
private theorem n1916_0_0j6 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1916_0_0v (fun _ => activeSpan123) n1916_0_0t6
private theorem n1916_0_0j7 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t7
private theorem n1916_0_0j8 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t8
private theorem n1916_0_0j9 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1916_0_0v (by simp) n1916_0_0t9
private theorem n1916_0_0j4 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1916_valid endpointValue1917_valid endpointPass1916_4
private theorem n1916_0_0j10 : SpanFeatureComponent (atomOwner ⟨1916,by decide⟩) 123 (⟨54427357,88473600,by decide,by decide⟩ : ℚ) (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1916_valid endpointValue1917_valid endpointPass1916_10
theorem atomReplay1916 : Numerics.SpanFeatureBounds (atomOwner ⟨1916,by decide⟩) (atomSpan ⟨1916,by decide⟩) (atomLeft ⟨1916,by decide⟩) (atomRight ⟨1916,by decide⟩) := by
  have hs : atomSpan ⟨1916,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1916,by decide⟩ = (⟨54427357,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1916,by decide⟩ = (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1916_0_0j0
  · exact n1916_0_0j1
  · exact n1916_0_0j2
  · exact n1916_0_0j3
  · exact n1916_0_0j4
  · exact n1916_0_0j5
  · exact n1916_0_0j6
  · exact n1916_0_0j7
  · exact n1916_0_0j8
  · exact n1916_0_0j9
  · exact n1916_0_0j10
private theorem n1917_0_0j0 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t0
private theorem n1917_0_0j1 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t1
private theorem n1917_0_0j2 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t2
private theorem n1917_0_0j3 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t3
private theorem n1917_0_0j5 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t5
private theorem n1917_0_0j6 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1917_0_0v (fun _ => activeSpan123) n1917_0_0t6
private theorem n1917_0_0j7 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t7
private theorem n1917_0_0j8 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t8
private theorem n1917_0_0j9 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1917_0_0v (by simp) n1917_0_0t9
private theorem n1917_0_0j4 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1917_valid endpointValue1918_valid endpointPass1917_4
private theorem n1917_0_0j10 : SpanFeatureComponent (atomOwner ⟨1917,by decide⟩) 123 (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) (⟨129014673,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1917_valid endpointValue1918_valid endpointPass1917_10
theorem atomReplay1917 : Numerics.SpanFeatureBounds (atomOwner ⟨1917,by decide⟩) (atomSpan ⟨1917,by decide⟩) (atomLeft ⟨1917,by decide⟩) (atomRight ⟨1917,by decide⟩) := by
  have hs : atomSpan ⟨1917,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1917,by decide⟩ = (⟨27866987191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1917,by decide⟩ = (⟨129014673,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1917_0_0j0
  · exact n1917_0_0j1
  · exact n1917_0_0j2
  · exact n1917_0_0j3
  · exact n1917_0_0j4
  · exact n1917_0_0j5
  · exact n1917_0_0j6
  · exact n1917_0_0j7
  · exact n1917_0_0j8
  · exact n1917_0_0j9
  · exact n1917_0_0j10
private theorem n1918_0_0j0 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t0
private theorem n1918_0_0j1 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t1
private theorem n1918_0_0j2 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t2
private theorem n1918_0_0j3 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t3
private theorem n1918_0_0j5 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t5
private theorem n1918_0_0j6 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1918_0_0v (fun _ => activeSpan123) n1918_0_0t6
private theorem n1918_0_0j7 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t7
private theorem n1918_0_0j8 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t8
private theorem n1918_0_0j9 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1918_0_0v (by simp) n1918_0_0t9
private theorem n1918_0_0j4 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1918_valid endpointValue1919_valid endpointPass1918_4
private theorem n1918_0_0j10 : SpanFeatureComponent (atomOwner ⟨1918,by decide⟩) 123 (⟨129014673,209715200,by decide,by decide⟩ : ℚ) (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1918_valid endpointValue1919_valid endpointPass1918_10
theorem atomReplay1918 : Numerics.SpanFeatureBounds (atomOwner ⟨1918,by decide⟩) (atomSpan ⟨1918,by decide⟩) (atomLeft ⟨1918,by decide⟩) (atomRight ⟨1918,by decide⟩) := by
  have hs : atomSpan ⟨1918,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1918,by decide⟩ = (⟨129014673,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1918,by decide⟩ = (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1918_0_0j0
  · exact n1918_0_0j1
  · exact n1918_0_0j2
  · exact n1918_0_0j3
  · exact n1918_0_0j4
  · exact n1918_0_0j5
  · exact n1918_0_0j6
  · exact n1918_0_0j7
  · exact n1918_0_0j8
  · exact n1918_0_0j9
  · exact n1918_0_0j10
private theorem n1919_0_0j0 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t0
private theorem n1919_0_0j1 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t1
private theorem n1919_0_0j2 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t2
private theorem n1919_0_0j3 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t3
private theorem n1919_0_0j5 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t5
private theorem n1919_0_0j6 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1919_0_0v (fun _ => activeSpan123) n1919_0_0t6
private theorem n1919_0_0j7 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t7
private theorem n1919_0_0j8 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t8
private theorem n1919_0_0j9 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1919_0_0v (by simp) n1919_0_0t9
private theorem n1919_0_0j4 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1919_valid endpointValue1920_valid endpointPass1919_4
private theorem n1919_0_0j10 : SpanFeatureComponent (atomOwner ⟨1919,by decide⟩) 123 (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) (⟨435430297,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1919_valid endpointValue1920_valid endpointPass1919_10
theorem atomReplay1919 : Numerics.SpanFeatureBounds (atomOwner ⟨1919,by decide⟩) (atomSpan ⟨1919,by decide⟩) (atomLeft ⟨1919,by decide⟩) (atomRight ⟨1919,by decide⟩) := by
  have hs : atomSpan ⟨1919,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1919,by decide⟩ = (⟨27867353309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1919,by decide⟩ = (⟨435430297,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1919_0_0j0
  · exact n1919_0_0j1
  · exact n1919_0_0j2
  · exact n1919_0_0j3
  · exact n1919_0_0j4
  · exact n1919_0_0j5
  · exact n1919_0_0j6
  · exact n1919_0_0j7
  · exact n1919_0_0j8
  · exact n1919_0_0j9
  · exact n1919_0_0j10

theorem replayPart59 : CoversIndices AtomReplayed 1888 1920 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1888 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1888
  · intro h
    exact atomReplay1889
  · intro h
    exact atomReplay1890
  · intro h
    exact atomReplay1891
  · intro h
    exact atomReplay1892
  · intro h
    exact atomReplay1893
  · intro h
    exact atomReplay1894
  · intro h
    exact atomReplay1895
  · intro h
    exact atomReplay1896
  · intro h
    exact atomReplay1897
  · intro h
    exact atomReplay1898
  · intro h
    exact atomReplay1899
  · intro h
    exact atomReplay1900
  · intro h
    exact atomReplay1901
  · intro h
    exact atomReplay1902
  · intro h
    exact atomReplay1903
  · intro h
    exact atomReplay1904
  · intro h
    exact atomReplay1905
  · intro h
    exact atomReplay1906
  · intro h
    exact atomReplay1907
  · intro h
    exact atomReplay1908
  · intro h
    exact atomReplay1909
  · intro h
    exact atomReplay1910
  · intro h
    exact atomReplay1911
  · intro h
    exact atomReplay1912
  · intro h
    exact atomReplay1913
  · intro h
    exact atomReplay1914
  · intro h
    exact atomReplay1915
  · intro h
    exact atomReplay1916
  · intro h
    exact atomReplay1917
  · intro h
    exact atomReplay1918
  · intro h
    exact atomReplay1919
end Frankl.CertificateFeature
